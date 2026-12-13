import Langlands.Representation.RealReductive.BlattnerCartanTraceStatement
import Langlands.Representation.RealReductive.BlattnerModelDescentStatement
import Langlands.Representation.RealReductive.CompactCartanIntegralCoverStatement
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.EllipticCartanLocalRepresentations
import Langlands.Representation.RealReductive.IntegralBlattnerConstructionStatement
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityStatement
import Langlands.Representation.RealReductive.UnitaryTensoringImage

/-! # Realization of regular parameters from Blattner models on a full norm-one slice -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory
open scoped Langlands.RealReductive TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w s

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- Pull a coinvariant eigenfunctional back along a surjective Lie intertwiner. -/
theorem GKModule.HasStrictCoinvariants.of_surjective
    {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, s} R}
    (hX : X.HasStrictCoinvariants) (e : X.Space →ₗ[ℂ] Y.Space) (he : Function.Surjective e)
    (hd : ∀ Z x, e (X.lieAction Z x) = Y.lieAction Z (e x)) : Y.HasStrictCoinvariants := by
  intro P hP f hf hk η hη
  refine hX P hP (f.comp e) ?_ ?_ η ?_
  · intro h
    apply hf
    ext y
    obtain ⟨x, rfl⟩ := he y
    exact DFunLike.congr_fun h x
  · rw [GKModule.nilradicalPower_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨Z, hZ, x, _, rfl⟩
    change f (e (X.lieAction Z x)) = 0
    rw [hd]
    apply LinearMap.mem_ker.mp
    apply hk
    rw [GKModule.nilradicalPower_succ]
    exact Submodule.subset_span ⟨Z, hZ, e x, Submodule.mem_top, rfl⟩
  · intro H x
    rw [LinearMap.comp_apply, hd, hη, LinearMap.comp_apply]

namespace RealReductiveGroup

section Transport

variable {t : LieSubalgebra ℝ R.lieAlgebra}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type s} [AddCommGroup W] [Module ℂ W]
  {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {d' : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W}

theorem map_compactCartanHighestWeightSpace (C : Set (t →ₗ[ℝ] ℂ)) (ν : t →ₗ[ℝ] ℂ)
    (e : V ≃ₗ[ℂ] W) (hd : ∀ Z x, e (d Z x) = d' Z (e x)) :
    (R.compactCartanHighestWeightSpace C d ν).map e.toLinearMap =
      R.compactCartanHighestWeightSpace C d' ν := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, e.symm_apply_apply]
  simp only [R.mem_compactCartanHighestWeightSpace, R.mem_compactCartanWeightSpace,
    ← hd, ← map_smul, e.injective.eq_iff, map_eq_zero_iff _ e.injective]

/-- Restriction of a Lie intertwining equivalence to the highest weight spaces. -/
def compactCartanHighestWeightSpaceEquiv (C : Set (t →ₗ[ℝ] ℂ)) (ν : t →ₗ[ℝ] ℂ)
    (e : V ≃ₗ[ℂ] W) (hd : ∀ Z x, e (d Z x) = d' Z (e x)) :
    R.compactCartanHighestWeightSpace C d ν ≃ₗ[ℂ] R.compactCartanHighestWeightSpace C d' ν :=
  e.ofSubmodules _ _ (map_compactCartanHighestWeightSpace C ν e hd)

/-- A Lie intertwining equivalence identifies all highest weight spaces and thus
preserves the full Blattner multiplicity formula. -/
theorem HasBlattnerSpectrum.of_equiv
    {lam : t →ₗ[ℝ] ℂ}
    (h : R.HasBlattnerSpectrum t lam d) (e : V ≃ₗ[ℂ] W)
    (hd : ∀ Z x, e (d Z x) = d' Z (e x)) : R.HasBlattnerSpectrum t lam d' := by
  obtain ⟨act, sgn, ha, hm⟩ := h
  refine ⟨act, sgn, ha, fun ν => ?_⟩
  let C := R.compactPositiveRoots (R.positiveRootsOfForm t lam)
  have hmap := map_compactCartanHighestWeightSpace C ν e hd
  let E := compactCartanHighestWeightSpaceEquiv C ν e hd
  obtain ⟨hfin, hzero, hdim⟩ := hm ν
  refine ⟨FiniteDimensional.of_injective E.symm.toLinearMap E.symm.injective, ?_, ?_⟩
  · intro hν
    refine hmap.symm.trans ?_
    rw [show R.compactCartanHighestWeightSpace C d ν = ⊥ from hzero hν, Submodule.map_bot]
  · intro hν
    exact congrArg Nat.cast E.finrank_eq.symm |>.trans (hdim hν)

end Transport

/-- Descend an integral model on a compact Cartan cover to the given parameter. -/
theorem exists_blattnerModel_of_integralCover
    (hBuild : IntegralBlattnerConstructionStatement.{u, v, w})
    (hCover : CompactCartanIntegralCoverStatement R)
    (hDesc : BlattnerModelDescentStatement.{u, v, w} R)
    (hc : ConnectedSpace G) (t : LieSubalgebra ℝ R.lieAlgebra) (ht : R.IsCompactCartan t)
    (lam : t →ₗ[ℝ] ℂ) (hlam : R.IsHarishChandraParameter t lam) (hr : R.IsRegularParameter t lam) :
    ∃ X : GKModule.{u, v, w} R, R.IsBlattnerModel t lam X := by
  obtain ⟨B, _, _, _, _, _, H, _, _, _, S, t', p, e, hH, ht', hp, hlift⟩ := hCover hc t ht
  obtain ⟨hν, hreg, hint⟩ := hlift lam hlam hr
  obtain ⟨X, hX⟩ := hBuild B H S hH t' ht' _ hν hreg hint
  obtain ⟨Y, _, hY, -⟩ := hDesc hc B H S hH t t' ht ht' p e hp lam hlam hr hν hreg X hX
  exact ⟨Y, hY⟩

/-- On a connected full slice the globalization of a Blattner model has the
prescribed parameter, assuming the strict coinvariant criterion, regularity
and the compact trace formula. -/
theorem IsBlattnerModel.exists_discreteSeriesOfParameter
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ}
    {X : GKModule.{u, v, w} R} (hX : R.IsBlattnerModel t lam X)
    (hSq : StrictCoinvariantSquareIntegrabilityStatement.{u, v, w} R)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (hTrace : BlattnerCartanTraceStatement.{u, v, w} R)
    (hc : ConnectedSpace G) (h₀ : R.zeroGroup = ⊤)
    (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (ht : R.IsCompactCartan t) (hlam : R.IsHarishChandraParameter t lam)
    (hr : R.IsRegularParameter t lam) :
    ∃ π : HilbertRepresentation.{v, w} G, R.IsDiscreteSeriesOfParameter t lam μ π := by
  obtain ⟨hirr, hadm, ⟨b, hb⟩, hstrict, hspec, -⟩ := hX
  obtain ⟨π, e, he⟩ := UnitaryCompletion.exists_isUnitaryGlobalization b X.compatible hadm
    (fun Y => hb ((1 : ℂ) ⊗ₜ[ℝ] Y) ⟨Y, rfl⟩)
  have hπ := he.isIrreducible hirr
  have hI := R.isInnerType_of_connectedSpace
  have hMod := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hds := hSq hI h₀ π hπ he.1 _ _ hMod
    (hstrict.of_surjective e.toLinearMap e.surjective he.map_lie) μ hμ
  let j := R.fullSliceEquiv h₀
  have hirr₀ : (π.restrict R.zeroGroup).IsIrreducible :=
    ⟨hπ.1, fun W hClosed hInv => hπ.2 W hClosed fun g x hx => hInv (j.symm g) x hx⟩
  obtain ⟨Θ, hΘ, -⟩ := exists_regularCharacter_of_isIrreducible_isUnitary_restrict
    hHC hI μ hμ π 1 hirr₀ hds.1
  exact ⟨π, ht, hlam, hr, hμ, hπ, hds, 1, Θ, hΘ, hTrace hc t ht lam hlam hr μ hμ π hπ
    he.1 _ _ hMod (hspec.of_equiv e he.map_lie) Θ hΘ⟩

/-- Realization on the connected full slice needs only the construction side
of the Blattner model argument. -/
theorem fullSliceRegularParameterExistence_of_blattner
    (R : RealReductiveGroup A G)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (hBuild : IntegralBlattnerConstructionStatement.{u, v, w})
    (hCover : CompactCartanIntegralCoverStatement R)
    (hDesc : BlattnerModelDescentStatement.{u, v, w} R)
    (hSq : StrictCoinvariantSquareIntegrabilityStatement.{u, v, w} R)
    (hTrace : BlattnerCartanTraceStatement.{u, v, w} R) :
    DiscreteSeriesRegularParameterExistenceOnFullSliceStatement.{u, v, w} R := by
  intro hc h₀ μ hμ t lam ht hlam hr
  obtain ⟨X, hX⟩ := exists_blattnerModel_of_integralCover hBuild hCover hDesc hc t ht lam hlam hr
  exact hX.exists_discreteSeriesOfParameter hSq hHC hTrace hc h₀ μ hμ ht hlam hr

end RealReductiveGroup

end Langlands.RealReductive
