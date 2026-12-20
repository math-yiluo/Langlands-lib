import Langlands.Representation.RealReductive.RegularLimitCharacter
import Langlands.Representation.RealReductive.TranslationAdjacentSum

/-! # Translation by zero of a discrete series -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Archimedean Langlands.Algebra
open scoped TensorProduct Langlands.RealReductive
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)} {lam : t →ₗ[ℝ] ℂ}
set_option maxHeartbeats 1000000
namespace GKModule

/-- The trivial one-dimensional module for the Harish-Chandra pair. -/
abbrev trivialLine (R : RealReductiveGroup A G) : GKModule.{u,v,0} R where
  Space := ℂ
  compactAction := 1
  lieAction := 0
  compatible := by
    refine ⟨fun _ => by unfold FiniteVectors.IsFiniteVector; infer_instance,
      fun v ℓ => by change Continuous (fun _ : R.maximalCompact => ℓ v); exact continuous_const, ?_, fun _ _ _ => rfl⟩
    intro γ X hγ v ℓ
    change HasDerivAt (fun _ : ℝ => ℓ v) (ℓ 0) 0
    rw [map_zero]
    exact hasDerivAt_const _ _
theorem trivialLine_irreducible (R : RealReductiveGroup A G) : (trivialLine R).IsIrreducible := by
  refine ⟨inferInstanceAs (Nontrivial ℂ), ?_⟩
  intro W _ _
  exact eq_bot_or_eq_top (W : Submodule ℂ ℂ)

theorem trivialLine_bottom (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ) :
    R.IsCompactCartanBottomVector Δ 0 (trivialLine R).lieAction (1 : ℂ) := by
  refine ⟨one_ne_zero, R.compactCartanWeightSpaces_of_cyclic_lowestWeight ht hΔ ?_
    (fun _ _ _ _ => rfl) ?_⟩
  · apply R.mem_compactCartanWeightSpace.mpr
    intro Z
    change (0 : ℂ) = (0 : ℂ) • (1 : ℂ)
    rw [zero_smul]
  · apply top_unique
    intro z _
    have h := Submodule.smul_mem _ (z : ℂ) (mem_cyclicLieSubmodule (trivialLine R).lieAction (1 : ℂ))
    simpa only [smul_eq_mul, mul_one] using h

theorem isEquivalent_tensor_trivialLine (X : GKModule.{u,v,w} R) :
    X.IsEquivalent (X.tensor (trivialLine R)) := by
  refine ⟨(TensorProduct.rid ℂ X.Space).symm, fun _ _ => rfl, ?_⟩
  intro Z x
  change X.lieAction Z x ⊗ₜ[ℂ] (1 : ℂ) =
    tensorLieAction X.lieAction (trivialLine R).lieAction Z (x ⊗ₜ[ℂ] (1 : ℂ))
  rw [tensorLieAction_tmul]
  change _ = _ + x ⊗ₜ[ℂ] (0 : ℂ)
  rw [TensorProduct.tmul_zero, add_zero]

theorem isEquivalent_own_block (X : GKModule.{u,v,w} R) (hI : R.IsInnerType)
    {χ : R.envelopingCenter →ₐ[ℂ] ℂ} (hχ : HasSpecifiedInfinitesimalCharacter R X.lieAction χ) :
    X.IsEquivalent (X.generalizedCentralBlock χ hI) := by
  have he : generalizedEigenspace X.lieAction χ = ⊤ := by
    apply top_unique
    intro x _
    apply mem_generalizedEigenspace.mpr
    intro z
    refine ⟨1, ?_⟩
    rw [hχ z, Algebra.algebraMap_eq_smul_one, sub_self, pow_one, LinearMap.zero_apply]
  let S := generalizedEigenspace X.lieAction χ
  have hsurj : Function.Surjective S.subtype := fun x => ⟨⟨x, by rw [show S = ⊤ from he]; trivial⟩,rfl⟩
  let e := LinearEquiv.ofBijective S.subtype ⟨Subtype.val_injective, hsurj⟩
  exact IsEquivalent.symm (X := X.generalizedCentralBlock χ hI) (Y := X)
    ⟨e, fun _ _ => rfl, fun _ _ => rfl⟩

end GKModule
namespace RealReductiveGroup
variable [ConnectedSpace G] {π : HilbertRepresentation.{v,w} G}
open private positiveRootsOfForm_dominant_regular from Langlands.Representation.RealReductive.CayleyLeviConnectedSeries

theorem isDownwardTranslation_zero (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hχ : HasSpecifiedInfinitesimalCharacter R (hilbertGKModule R π).lieAction
      (R.compactCartanCentralCharacter ht hΔ lam)) : R.IsDownwardTranslation ht hΔ lam 0 π π := by
  have hI := R.isInnerType_of_connectedSpace
  obtain ⟨F,hF,he⟩ := exists_hilbertBottomFactor_of_irreducible.{u,v,0,w} hI ht hΔ
    (GKModule.trivialLine_irreducible R) (GKModule.trivialLine_bottom ht hΔ)
  let X := hilbertGKModule R π
  have hx := X.isEquivalent_tensor_trivialLine.trans ((GKModule.isEquivalent_refl X).tensorCongr he)
  exact ⟨F, by rw [neg_zero]; exact hF, (X.isEquivalent_own_block hI hχ).trans
    (hx.generalizedCentralBlock _ hI)⟩

/-- A discrete series is a limit for its own parameter in the dominant chamber. -/
theorem IsDiscreteSeriesOfParameter.isLimitOfDiscreteSeries
    [mspace : MeasurableSpace R.zeroGroup] [bs : BorelSpace R.zeroGroup] {m : Measure R.zeroGroup}
    (hπ : R.IsDiscreteSeriesOfParameter t lam m π) (hΔ : R.IsPositiveSystem t Δ)
    (hd : R.IsDominant t Δ lam) : R.IsLimitOfDiscreteSeries t lam Δ π := by
  have ht := hπ.1
  have hpos := positiveRootsOfForm_dominant_regular ht hΔ hd hπ.2.2.1
  have hχ := R.hasSpecifiedInfinitesimalCharacter_of_isDiscreteSeriesOfParameter ht hΔ hπ hpos
  have hzero : R.IsDominant t Δ 0 := fun α _ => by simp [rootPairing]
  exact (isLimitOfDiscreteSeries_iff_downwardTranslation ht hΔ hd).mpr
    ⟨0, (R.analyticallyIntegralForms t).zero_mem, hzero, mspace, bs, m, π,
      by rw [add_zero]; exact hπ, isDownwardTranslation_zero ht hΔ hχ⟩

end RealReductiveGroup
end Langlands.RealReductive
