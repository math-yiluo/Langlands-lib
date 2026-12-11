import Langlands.Representation.RealReductive.CartanConnectedSingularOccurrence
import Langlands.Representation.RealReductive.CartanIdentityComponentFormulaParameter
import Langlands.Representation.RealReductive.CompactCartanSingularSimpleRoot
import Langlands.Representation.RealReductive.EllipticCartanInducedDiscreteSeries

/-! # Local representations for elliptic Cartan occurrence -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory
open scoped Langlands.RealReductive

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The regular-parameter existence clause of discrete-series parametrization on
a connected group that equals its norm-one subgroup. -/
def DiscreteSeriesRegularParameterExistenceOnFullSliceStatement (S : RealReductiveGroup A G) :
    Prop :=
  ConnectedSpace G → S.zeroGroup = ⊤ →
    ∀ (μ : Measure S.zeroGroup), μ.IsHaarMeasure →
    ∀ (t : LieSubalgebra ℝ S.lieAlgebra) (lam : t →ₗ[ℝ] ℂ),
      S.IsCompactCartan t → S.IsHarishChandraParameter t lam → S.IsRegularParameter t lam →
      ∃ τ : HilbertRepresentation.{v, w} G, S.IsDiscreteSeriesOfParameter t lam μ τ

namespace RealReductiveGroup

private theorem positiveRootsOfForm_eq_of_dominant_regular
    (S : RealReductiveGroup A G) {t : LieSubalgebra ℝ S.lieAlgebra} {lam : t →ₗ[ℝ] ℂ}
    {Δ : Set (t →ₗ[ℝ] ℂ)} (ht : S.IsCompactCartan t) (hΔ : S.IsPositiveSystem t Δ)
    (hDom : S.IsDominant t Δ lam) (hReg : S.IsRegularParameter t lam) :
    S.positiveRootsOfForm t lam = Δ := by
  have hNeg (α : t →ₗ[ℝ] ℂ) : S.rootPairing t lam (-α) = -S.rootPairing t lam α := by
    simp only [S.rootPairing_eq_im_apply_corootVector t ht.1, LinearMap.neg_apply, Complex.neg_im]
  ext α
  constructor
  · intro hα
    rcases S.mem_or_neg_mem_of_isPositiveSystem ht hΔ hα.1 with h | h
    · exact h
    · have hNonneg := hDom (-α) h
      rw [hNeg] at hNonneg
      exact (not_le_of_gt hα.2 (neg_nonneg.mp hNonneg)).elim
  · intro hα
    have hRoot := IsPositiveSystem.isRoot S t hΔ hα
    exact ⟨hRoot, lt_of_le_of_ne (hDom α hα) (hReg α hRoot).symm⟩

variable {R : RealReductiveGroup A G} (hc : R.IsConnectedRealPoints)
  {h : LieSubalgebra ℝ R.lieAlgebra} (hell : R.IsEllipticCartan h)
  {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)

local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "R₀" => R.zeroReductive hI
local notation "S" => identityComponent R₀
local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "t" => identityComponentCartanSubalgebra R₀ (R.zeroCartanSubalgebra hI h)
local notation "restr" => R.zeroCartanIdentityComponentRestriction hI h

private theorem isHaarMeasure_identityComponentSlice
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype).IsHaarMeasure := by
  let μH := R.zeroGroupIdentityComponentMeasure μ
  let : μH.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentMeasure hI μ
  let := R.secondCountableTopology_zeroGroup
  exact Measure.IsHaarMeasure.comap (f := (S).zeroGroup.subtype) (mH := inferInstance) μH
    ((S).fullSliceEquiv (R.zeroGroup_identityComponent_zeroReductive hI)).toHomeomorph.isOpenEmbedding

private theorem identityComponentSlice_splitComponent_eq_bot :
    (S).splitComponent = ⊥ := by
  have hS : (S).IsInnerType := Bridge.isInnerType_identityComponent _ (R.zeroReductive_isInnerType hI)
  have htop := R.zeroGroup_identityComponent_zeroReductive hI
  refine eq_bot_iff.mpr fun a ha => Subgroup.mem_bot.mpr ?_
  apply (S).eq_one_of_mem_zeroGroup_of_mem_splitComponent hS _ ha
  rw [htop]
  exact Subgroup.mem_top a

include hell hP in
/-- Realizing the restricted regular parameter on the identity component of the
norm-one group gives a discrete-series Cartan occurrence witness on the full group. -/
theorem exists_ellipticCartanDiscreteSeries_of_regularDifferential
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (hExist : DiscreteSeriesRegularParameterExistenceOnFullSliceStatement.{u, v, w} (S))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {η : R.rhoCover h P →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hNo : ¬ R.HasNegativeRhoCoverWeylStabilizer h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    (hReg : R.IsRegularParameter h lam) :
    ∃ (δ : HilbertRepresentation.{v, w} G) (Θ : R.zeroGroup → ℂ),
      R.IsDiscreteSeriesModuloSplit μ 1 δ ∧ IsRegularCharacterFunction δ 1 μ Θ ∧
      ∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient h P Θ η c := by
  let ν := (R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype
  obtain ⟨Q, hQ, ht, hΔ, hDom, hInt, _, hReg₀⟩ :=
    R.exists_identityComponentZeroCartanParameter_of_isRhoCoverDifferential
      hI hc hell hP hη hNo hLam
  have hRegular := hReg₀.mpr hReg
  let Δ := restr '' (Q : Set (h →ₗ[ℝ] ℂ))
  obtain ⟨τ, _, _, _, _, hIrr, hDS, χ, Φ, hΦ, hF⟩ :=
    hExist (connectedSpace_connectedComponentOfOne R.zeroGroup)
      (R.zeroGroup_identityComponent_zeroReductive hI) ν (isHaarMeasure_identityComponentSlice hc μ)
      t (restr lam) ht ⟨Δ, hΔ, hDom, hInt⟩ hRegular
  have hχ : χ = 1 := by
    ext a
    have ha : a = 1 :=
      Subtype.ext (Subgroup.mem_bot.mp (identityComponentSlice_splitComponent_eq_bot hc ▸ a.property))
    simp [ha]
  subst χ
  have hFormula : R.HasRestrictedCompactCartanCharacterFormula hI h lam Q Φ := by
    change (S).IsCompactCartanCharacterFormula t (restr lam) Δ Φ
    have hΔeq : (S).positiveRootsOfForm t (restr lam) = Δ :=
      positiveRootsOfForm_eq_of_dominant_regular (S) ht hΔ hDom hRegular
    rw [← hΔeq]
    exact ((S).isDiscreteSeriesCharacterFormula_iff t _ _).mp hF
  have hNum := R.hasPrescribedIdentityComponentCartanNumerator_of_restrictedFormula
    hI h hc hell hP hQ hη hLam hFormula
  have htop := R.zeroGroup_identityComponent_zeroReductive hI
  have hUnit : τ.IsUnitary := fun g x y => hDS.1 ⟨g, htop ▸ Subgroup.mem_top g⟩ x y
  exact exists_induced_ellipticCartanDiscreteSeries hc hell hP hHC μ hUnit hIrr
    (hasSquareIntegrableIdentityComponentCoefficients_of_discreteSeries hI μ hIrr hDS)
    hΦ hη.1 hNo hNum

/-- A singular genuine differential with no negative stabilizer gives a
nondegenerate limit on the identity component and its prescribed numerator. -/
theorem exists_identityComponentCartanLimit_with_prescribedNumerator
    (hRank : R.HasSplitRankAtMostOne)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (hExist : NondegenerateLimitExistenceRankOneStatement.{u, v, w} (S))
    (hFormula : LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement.{u, v, w} R)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {η : R.rhoCover h P →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hNo : ¬ R.HasNegativeRhoCoverWeylStabilizer h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    (hSing : ¬ R.IsRegularParameter h lam) :
    ∃ (Q : Finset (h →ₗ[ℝ] ℂ)) (τ : HilbertRepresentation.{v, w} H)
      (Φ : (S).zeroGroup → ℂ),
      let Δ := restr '' (Q : Set (h →ₗ[ℝ] ℂ))
      τ.IsIrreducible ∧ τ.IsUnitary ∧
      (S).IsLimitOfDiscreteSeries t (restr lam) Δ τ ∧
      (S).IsNondegenerateParameter t (restr lam) Δ ∧
      IsRegularCharacterFunction τ (1 : (S).splitComponent →* ℂˣ)
        ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype) Φ ∧
      HasPrescribedIdentityComponentCartanNumerator hc hell hP Φ η := by
  obtain ⟨Q, hQ, τ, hIrr, hUnit, hLimit, hND⟩ :=
    R.exists_identityComponentZeroCartanLimit_of_singularRhoCoverDifferential
      hI h hRank hExist hc hell hP hη hNo hLam hSing
  let ν := (R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype
  have hν := isHaarMeasure_identityComponentSlice hc μ
  have hS : (S).IsInnerType := Bridge.isInnerType_identityComponent _ (R.zeroReductive_isInnerType hI)
  let e := (S).fullSliceEquiv (R.zeroGroup_identityComponent_zeroReductive hI)
  have hIrr₀ : (τ.restrict (S).zeroGroup).IsIrreducible :=
    ⟨hIrr.1, fun W hClosed hInv => hIrr.2 W hClosed fun g x hx => hInv (e.symm g) x hx⟩
  obtain ⟨Φ, hΦ, -⟩ := exists_regularCharacter_of_isIrreducible_isUnitary_restrict
    hHC hS ν hν τ 1 hIrr₀ (fun g x y => hUnit (g : H) x y)
  have hF : R.HasRestrictedCompactCartanCharacterFormula hI h lam Q Φ :=
    hFormula hRank hc (connectedSpace_connectedComponentOfOne R.zeroGroup)
      t (restr lam) (restr '' (Q : Set (h →ₗ[ℝ] ℂ))) τ hLimit ν 1 Φ hν hΦ
  exact ⟨Q, τ, Φ, hIrr, hUnit, hLimit, hND, hΦ,
    R.hasPrescribedIdentityComponentCartanNumerator_of_restrictedFormula
      hI h hc hell hP hQ hη hLam hF⟩

end RealReductiveGroup

end Langlands.RealReductive
