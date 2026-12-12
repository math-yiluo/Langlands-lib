import Langlands.Representation.RealReductive.CompactEnvelopingInductionUniversalStatement
import Langlands.Representation.Archimedean.EnvelopingInduction

/-! # Proof of the universal property of compact enveloping induction -/

open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Algebra Langlands.Archimedean.HarishChandraPair
open Langlands.Archimedean.InfinitesimalCharacter UniversalEnvelopingAlgebra
open CompactEnvelopingInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

private theorem intertwines_enveloping {L V W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ V)
    (d' : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ W)
    (t : V →ₗ[ℂ] W)
    (h : ∀ (Z : L) (x : V), t (d (ι ℂ Z) x) = d' (ι ℂ Z) (t x))
    (a : UniversalEnvelopingAlgebra ℂ L) (x : V) :
    t (d a x) = d' a (t x) := by
  induction a using envInduction generalizing x with
  | algebraMap c =>
    rw [d.commutes, d'.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      map_smul]
  | ι Z => exact h Z x
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb, LinearMap.add_apply]
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Tensoring over the compact enveloping algebra gives the extension and its uniqueness. -/
theorem compactEnvelopingInductionUniversal (R : RealReductiveGroup 𝔸 G) :
    CompactEnvelopingInductionUniversalStatement.{u, v, w, w'} R := by
  intro E X t hK hLie
  let d := lift ℂ X.lieAction
  have hcompact (Z : R.kAlgebra) (e : E.Space) :
      t (coefficientAction E (ι ℂ Z) e) = d (compactInclusion R (ι ℂ Z)) (t e) := by
    change t (lift ℂ E.lieAction (ι ℂ Z) e) =
      lift ℂ X.lieAction (LieEnvelopingEquiv.map R.kAlgebra.incl (ι ℂ Z)) (t e)
    rw [lift_ι_apply, LieEnvelopingEquiv.map_generator, lift_ι_apply]
    exact hLie Z e
  have hbalance (b : UniversalEnvelopingAlgebra ℂ R.kAlgebra) (e : E.Space) :
      t (coefficientAction E b e) = d (compactInclusion R b) (t e) :=
    intertwines_enveloping (coefficientAction E) (d.comp (compactInclusion R)) t hcompact b e
  let U := UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
  let T : U ⊗[ℂ] E.Space →ₗ[ℂ] X.Space :=
    TensorProduct.lift d.toLinearMap ∘ₗ TensorProduct.map LinearMap.id t
  have hT (a : U) (e : E.Space) : T (a ⊗ₜ[ℂ] e) = d a (t e) := by
    simp [T]
  have hker : InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E) ≤
      LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, e, rfl⟩
    change T _ = 0
    rw [map_sub, hT, hT, map_mul, Module.End.mul_apply, ← hbalance, sub_self]
  let f : Space E →ₗ[ℂ] X.Space :=
    (InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E)).liftQ T hker
  have hf (a : U) (e : E.Space) : f (tensor E a e) = d a (t e) := hT a e
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    have heq : f.comp (groupAction E k) = (X.compactAction k).comp f := by
      apply InducedAlgebraModule.hom_ext
      intro a e
      change f (groupAction E k (tensor E a e)) = X.compactAction k (f (tensor E a e))
      rw [groupAction_tensor, hf, hf, hK]
      exact (rep_lift_eq R X.compatible k a (t e)).symm
    exact DFunLike.congr_fun heq
  · intro Z
    have heq : f.comp (lieAction E Z) = (X.lieAction Z).comp f := by
      apply InducedAlgebraModule.hom_ext
      intro a e
      change f (lieAction E Z (tensor E a e)) = X.lieAction Z (f (tensor E a e))
      rw [lieAction_tensor, hf, hf, map_mul, Module.End.mul_apply]
      rw [show d (ι ℂ Z) = X.lieAction Z from lift_ι_apply ℂ X.lieAction Z]
    exact DFunLike.congr_fun heq
  · intro e
    rw [hf, map_one, Module.End.one_apply]
  · intro f' hf'
    have hgen (Z : R.complexLieAlgebra) (x : Space E) :
        f' (envelopingAction E (ι ℂ Z) x) = d (ι ℂ Z) (f' x) := by
      rw [show d (ι ℂ Z) = X.lieAction Z from lift_ι_apply ℂ X.lieAction Z]
      exact hf'.2.1 Z x
    apply InducedAlgebraModule.hom_ext
    intro a e
    change f' (tensor E a e) = f (tensor E a e)
    rw [hf]
    have heq := intertwines_enveloping (envelopingAction E) d f' hgen a (tensor E 1 e)
    rwa [envelopingAction_tensor, mul_one, hf'.2.2] at heq

end Langlands.RealReductive
