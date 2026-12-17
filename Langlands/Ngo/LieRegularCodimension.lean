import Langlands.Ngo.LieRegularPrincipal
import Langlands.Ngo.LinearAvoidanceHeight

/-! # Cutting the nonregular cone by a three-parameter family -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped Langlands.GroupScheme.Lie.FieldLie
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
  (ho : IsOpen (lieRegularSet p b))
  {K : Type u} [Field K] [Algebra k K]

private theorem evalPoint_vector (v : Additive (lieKernel G K)) :
    evalPoint k (Lie.identityCotangent G) (Lie.kernelFunctional G K v) =
      (Lie.vectorPoints G K v).left (⊥ : PrimeSpectrum K) := by
  apply PrimeSpectrum.ext
  change RingHom.ker (Lie.evaluation G K v) =
    Ideal.comap (Lie.evaluation G K v).toRingHom ⊥
  rfl

include hb ho in
private theorem nonregular_closed_under_scaling
    (φ : Lie.identityCotangent G →ₗ[k] K) {c : K} (hc : c ≠ 0)
    (hx : evalPoint k _ φ ∉ lieRegular p b) :
    evalPoint k _ (c • φ) ∉ lieRegular p b := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  obtain ⟨v, rfl⟩ := (Lie.kernelFunctional G K).surjective φ
  rw [← (Lie.kernelFunctional G K).map_smul, evalPoint_vector]
  rw [evalPoint_vector] at hx
  intro h
  apply hx
  rw [← SetLike.mem_coe, lieRegular_eq_of_isOpen p b ho]
  have he := lieRegular_subset p b h
  change topologicalKrullDim ((stabProj b).left.fiber
    ((Lie.vectorPoints G K (c • v)).left (⊥ : PrimeSpectrum K))) = _ at he
  rw [stabilizerDimension_smul b hb v hc] at he
  exact he

private theorem sum_equiv {L V W : Type u} [Field L] [AddCommGroup V] [Module L V]
    [AddCommGroup W] [Module L W] (e : V ≃ₗ[L] W) (x : Fin 3 → V) :
    e (∑ i, x i) = ∑ i, e (x i) := map_sum e _ _

private theorem functional_sum (v : Fin 3 → Additive (lieKernel G k)) (a : Fin 3 → K) :
    Lie.kernelFunctional G K (∑ i, a i • lieKernelMapLinear G (Algebra.ofId k K) (v i)) =
      ∑ i, a i • (Algebra.linearMap k K).comp (Lie.kernelFunctional G k (v i)) := by
  rw [sum_equiv]
  apply Finset.sum_congr rfl
  intro i _
  rw [(Lie.kernelFunctional G K).map_smul]
  exact congrArg (fun f : Lie.identityCotangent G →ₗ[k] K => a i • f)
    (Lie.kernelFunctional_naturality G (Algebra.ofId k K) (v i))

include hb ho in
/-- A three-parameter family regular off the origin forces the codimension
bound at every nonregular point. -/
theorem three_le_stalk_of_regular_family (v : Fin 3 → Additive (lieKernel G k))
    (hv : ∀ (L : Type u) [Field L] [Algebra k L] (a : Fin 3 → L), a ≠ 0 →
      (Lie.vectorPoints G L (∑ i, a i • lieKernelMapLinear G (Algebra.ofId k L) (v i))).left
        (⊥ : PrimeSpectrum L) ∈ lieRegular p b)
    (x : (Lie.vectorScheme G).left) (hx : x ∉ lieRegular p b) :
    3 ≤ ringKrullDim ((Lie.vectorScheme G).left.presheaf.stalk x) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : Module.Finite k (Lie.identityCotangent G) := Lie.finite_identityCotangent G
  let Z : Set (PrimeSpectrum (Lie.functionAlgebra G)) := {q | q ∉ lieRegular p b}
  have hZ : IsClosed Z := (lieRegular p b).isOpen.isClosed_compl
  have ht : 3 ≤ (x : PrimeSpectrum (Lie.functionAlgebra G)).asIdeal.height := by
    refine three_le_height_of_avoids k (Lie.identityCotangent G) Z hZ ?_
      (fun i => Lie.kernelFunctional G k (v i)) ?_ x hx
    · intro L _ _ φ c hc h
      exact nonregular_closed_under_scaling p b hb ho φ hc h
    · intro L _ _ a h
      by_contra ha
      apply h
      rw [← functional_sum v a, evalPoint_vector]
      exact hv L a ha
  rw [ringKrullDim_stalk_eq_coheight]
  change (3 : WithBot ℕ∞) ≤
    (Order.coheight (α := (Spec (CommRingCat.of (Lie.functionAlgebra G))).carrier) x : WithBot ℕ∞)
  rw [← idealHeight_eq_coheight]
  have h' := WithBot.coe_le_coe.mpr ht
  simpa using h'

end Langlands.Ngo
