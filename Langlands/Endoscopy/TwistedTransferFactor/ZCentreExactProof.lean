import Langlands.Endoscopy.TwistedTransferFactor.ZCentreExact
import Langlands.Endoscopy.TwistedTransferFactor.ZCentreLatticeProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralTorusProof
import Langlands.Topology.ComplexCharacterExtension
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Topological exactness by duality on finitely generated abelian groups -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Multiplicative

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup

universe u
set_option backward.isDefEq.respectTransparency false

namespace CentreLattice

attribute [local instance] evaluationTopology

variable {M N L : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]

/-- The topology of pointwise evaluation makes the complex points a topological group. -/
theorem points_group (M : Type*) [AddCommGroup M] : IsTopologicalGroup (Points M) := by
  let e : Points M →* (M → ℂˣ) :=
    { toFun := fun χ x => χ (ofAdd x), map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact IsInducing.isTopologicalGroup e ⟨rfl⟩

private theorem eval_embedding (M : Type*) [AddCommGroup M] :
    IsEmbedding (fun (χ : Points M) x => χ (ofAdd x)) := by
  refine ⟨⟨rfl⟩, fun χ ψ h => MonoidHom.ext fun x => ?_⟩
  exact congrFun h x.toAdd

private theorem eval_continuous (x : M) : Continuous (fun χ : Points M => χ (ofAdd x)) :=
  (continuous_apply x).comp (eval_embedding M).continuous

/-- Pullback along a quotient identifies characters trivial on its kernel. -/
theorem mem_pull_range (q : M →ₗ[ℤ] N) (hq : Function.Surjective q) (χ : Points M) :
    χ ∈ (pull q).range ↔ ∀ x : M, q x = 0 → χ (ofAdd x) = 1 := by
  constructor
  · rintro ⟨ψ, rfl⟩ x hx
    change ψ (ofAdd (q x)) = 1
    rw [hx, ofAdd_zero, map_one]
  · intro h
    let f := q.toAddMonoidHom.toMultiplicative
    have hf : Function.Surjective f := fun y => by
      obtain ⟨x, hx⟩ := hq y.toAdd
      exact ⟨ofAdd x, congrArg ofAdd hx⟩
    have hk : f.ker ≤ χ.ker := fun x hx => h x.toAdd hx
    obtain ⟨r, hr⟩ := hf.hasRightInverse
    exact ⟨f.liftOfRightInverse r hr ⟨χ, hk⟩, f.liftOfRightInverse_comp r hr ⟨χ, hk⟩⟩

/-- Lift evaluation indices along a surjection to recover the original topology. -/
theorem closed_pull (q : M →ₗ[ℤ] N) (hq : Function.Surjective q) :
    IsClosedEmbedding (pull q) := by
  obtain ⟨r, hr⟩ := hq.hasRightInverse
  let e := fun (χ : Points M) (x : N) => χ (ofAdd (r x))
  have he : Continuous e := continuous_pi fun x => eval_continuous (r x)
  refine ⟨IsEmbedding.of_comp (continuous_pull q) he ?_, ?_⟩
  · have heq : e ∘ pull q = fun χ x => χ (ofAdd x) := by
      funext χ x
      change χ (ofAdd (q (r x))) = _
      rw [hr x]
    rw [heq]
    exact eval_embedding N
  · have heq : Set.range (pull q) = ⋂ (x : M) (_ : q x = 0),
        {χ : Points M | χ (ofAdd x) = 1} := by
      ext χ
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact mem_pull_range q hq χ
    rw [heq]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (eval_continuous x) continuous_const

/-- Coordinates on the complex points of a finite free lattice. -/
private theorem free_coordinates (n : ℕ) :
    IsClosedEmbedding (fun (χ : Points (Fin n → ℤ)) i => χ (ofAdd (Pi.single i 1))) := by
  let e := fun (χ : Points (Fin n → ℤ)) (i : Fin n) => χ (ofAdd (Pi.single i 1))
  let g := fun (z : Fin n → ℂˣ) (x : Fin n → ℤ) => ∏ i, z i ^ x i
  have hg : Continuous g := continuous_pi fun x =>
    continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (x i)
  have hcomp : g ∘ e = fun χ x => χ (ofAdd x) := by
    funext χ x
    have hx := (Pi.basisFun ℤ (Fin n)).sum_repr x
    simp only [Pi.basisFun_repr, Pi.basisFun_apply] at hx
    change (∏ i, χ (ofAdd (Pi.single i 1)) ^ x i) = χ (ofAdd x)
    simpa only [ofAdd_sum, ofAdd_zsmul, map_prod, map_zpow] using
      congrArg (fun y => χ (ofAdd y)) hx
  have hs : Function.Surjective e := by
    intro z
    let χ : Points (Fin n → ℤ) :=
      { toFun := fun x => g z x.toAdd
        map_one' := by simp [g]
        map_mul' := fun x y => by simp [g, zpow_add, Finset.prod_mul_distrib] }
    refine ⟨χ, ?_⟩
    funext i
    change (∏ j, z j ^ ((Pi.single i 1 : Fin n → ℤ) j)) = z i
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  refine ⟨IsEmbedding.of_comp (f := e) (continuous_pi fun i => eval_continuous _) hg ?_, ?_⟩
  · rw [hcomp]
    exact eval_embedding _
  · rw [Set.range_eq_univ.mpr hs]
    exact isClosed_univ

/-- Finitely generated character modules give closed subgroups of finite complex tori. -/
theorem points_compactness (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] :
    LocallyCompactSpace (Points M) ∧ SigmaCompactSpace (Points M) := by
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' ℤ M
  have he := (free_coordinates n).comp (closed_pull q hq)
  let : SigmaCompactSpace ℂˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  exact ⟨he.locallyCompactSpace, he.sigmaCompactSpace⟩

/-- Duality turns injections into open quotients for finitely generated modules. -/
theorem open_pull (i : L →ₗ[ℤ] M) (hi : Function.Injective i)
    [Module.Finite ℤ L] [Module.Finite ℤ M] :
    IsOpenMap (pull i) ∧ IsQuotientMap (pull i) := by
  have hs : Function.Surjective (pull i) := fun χ =>
    Langlands.Topology.exists_complex_character_extension i.toAddMonoidHom.toMultiplicative
      (fun x y h => congrArg ofAdd (hi (a₁ := x.toAdd) (a₂ := y.toAdd) (congrArg toAdd h))) χ
  let := points_group M
  let := points_group L
  let := (points_compactness M).2
  let := (points_compactness L).1
  let := (eval_embedding L).t2Space
  have ho := (pull i).isOpenMap_of_sigmaCompact hs (continuous_pull i)
  exact ⟨ho, ho.isQuotientMap (continuous_pull i) hs⟩

theorem pull_exact (i : L →ₗ[ℤ] M) (q : M →ₗ[ℤ] N) (hq : Function.Surjective q)
    (h : i.range = q.ker) : (pull q).range = (pull i).ker := by
  ext χ
  rw [mem_pull_range q hq, MonoidHom.mem_ker]
  constructor
  · intro ht
    exact MonoidHom.ext fun x => ht (i x.toAdd) (show i x.toAdd ∈ q.ker by
      rw [← h]; exact ⟨_, rfl⟩)
  · intro ht x hx
    obtain ⟨y, rfl⟩ : x ∈ i.range := h.symm ▸ (show x ∈ q.ker from hx)
    exact DFunLike.congr_fun ht (ofAdd y)

end CentreLattice

open CentreLattice

/-- Apply topological character duality to the fundamental group exact sequence. -/
theorem zCentreExact : ZCentreExactStatement.{u} := by
  intro F E _ _ _ _ H z
  obtain ⟨hi, hp, hex⟩ := centralTorusFundamentalExactness.zExtension F E z
  let := (chosenChoice F z.H z.isZExtension.source_reductive).atChoice_finite E
  let := (chosenChoice F z.Z.toGrp
    z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting).atChoice_finite E
  exact ⟨closed_pull (projection E z) hp, pull_exact (inclusion E z) (projection E z) hp hex,
    open_pull (inclusion E z) hi⟩

end Langlands.Endoscopy.TwistedTransferFactor
