import Langlands.Endoscopy.Weighted.CentralizerArrangementInputs
import Langlands.Endoscopy.Weighted.CentralizerInclusion
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.GroupScheme.Rational.LeviSplitComponentRootDatumProof

/-! # Central directions of `G` are central in the connected centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.RealTorusSpace Langlands.AlgebraicGeometry.PointTopology

universe u v w

attribute [local instance] twistedHeightTopology

/-- A group scheme over a field with an integral model is locally of finite type: the generic
fibre of the model is, by base change, and it is isomorphic to the group. -/
theorem locallyOfFiniteType_of_model {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {G : GroupScheme (Spec (CommRingCat.of K))}
    (N : IntegralModel R K G) : LocallyOfFiniteType G.X.hom := by
  have : LocallyOfFiniteType N.genericFibre.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd N.group.X.hom (Spec.algebraMap R K)))
  have : IsIso N.genericIso.inv.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map N.genericIso.inv.hom.hom))
  rw [← Over.w N.genericIso.inv.hom.hom]
  infer_instance

/-- **Central directions of `G` are central in `D`.** -/
theorem centralizerCentralDirection : CentralizerCentralDirectionStatement.{u, v, w} := by
  intro F _ _ _ _ G M _ _ X B U m T H _ _ i j P S A' A i' i₀ f' f hS hA' hA hcomp x hx
  have := P.mono_incl
  have : LocallyOfFiniteType G.X.hom := locallyOfFiniteType_of_model T.ambient
  rw [mem_relativeCentralDirections] at hx ⊢
  intro β hβ
  rw [eval_cocharacterMapReal_apply]
  by_cases h0 : f ≫ β = 0
  · rw [h0, eval_eq_pair, TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
  · have hβG : β ∈ roots (i₀ ≫ P.incl) := roots_subset_comp P.incl i₀ hβ
    have hS' : f ≫ β ∈ roots (CommGroupScheme.groupHom f' ≫ i') := by
      rw [hcomp]
      exact (rootRestriction f (i₀ ≫ P.incl) ⟨β, hβG, h0⟩).property
    obtain ⟨-, α, hα, hαβ⟩ := (mem_roots_comp_iff hA' hS f' i' (f ≫ β)).1 hS'
    rw [← hαβ, ← eval_cocharacterMapReal_apply]
    exact hx α hα

end Langlands.Endoscopy.Weighted
