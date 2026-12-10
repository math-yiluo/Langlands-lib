import Langlands.Representation.RealReductive.CartanConnectedSingularOccurrenceReductionStatement
import Langlands.Representation.RealReductive.CartanOccurrenceCoefficient
import Langlands.Representation.RealReductive.CartanWeylFinite
import Langlands.Representation.RealReductive.CartanZeroIdentityComponentParameter
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterReductionProof
import Langlands.Representation.RealReductive.EllipticCartanStructure
import Langlands.Representation.RealReductive.IdentityComponentHilbertExtension
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionProof
import Langlands.Representation.RealReductive.NondegenerateLimitExistenceStatement
import Langlands.Representation.RealReductive.ZeroIdentityComponentSplitRank

/-! # The limit with a prescribed genuine differential -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) (hI : R.IsInnerType) (h : LieSubalgebra ℝ R.lieAlgebra)

local notation "G₀" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "S" => R.zeroReductive hI
local notation "U" => identityComponent (S)
local notation "t" => identityComponentCartanSubalgebra (S) (R.zeroCartanSubalgebra hI h)
local notation "restr" => R.zeroCartanIdentityComponentRestriction hI h

/-- In split rank at most one, the prescribed singular existence assertion on the
identity component of `⁰G` gives a limit of the restricted genuine differential. -/
theorem exists_identityComponentZeroCartanLimit_of_singularRhoCoverDifferential
    (hRank : R.HasSplitRankAtMostOne)
    (hExist : NondegenerateLimitExistenceRankOneStatement.{u, v, w} (U))
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    {η : R.rhoCover h P →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hNo : ¬ R.HasNegativeRhoCoverWeylStabilizer h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    (hSingular : ¬ R.IsRegularParameter h lam) :
    ∃ Q : Finset (h →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem h Q ∧
      let Δ := restr '' (Q : Set (h →ₗ[ℝ] ℂ))
      let lam₀ := restr lam
      ∃ τ : HilbertRepresentation.{v, w} G₀,
        τ.IsIrreducible ∧ τ.IsUnitary ∧
        (U).IsLimitOfDiscreteSeries (t) lam₀ Δ τ ∧ (U).IsNondegenerateParameter (t) lam₀ Δ := by
  obtain ⟨Q, hQ, hCartan, hPositive, hDominant, hIntegral, hNondegenerate, hRegular⟩ :=
    R.exists_identityComponentZeroCartanParameter_of_isRhoCoverDifferential
      hI hR hh hP hη hNo hLam
  have hRank₀ := R.hasSplitRankAtMostOne_identityComponent_zeroReductive hI hRank
  obtain ⟨τ, hIrreducible, hUnitary, hLimit⟩ :=
    hExist hRank₀ (connectedSpace_connectedComponentOfOne R.zeroGroup)
      (t) (restr lam) (restr '' (Q : Set (h →ₗ[ℝ] ℂ)))
      hCartan hPositive hDominant hIntegral (hSingular ∘ hRegular.mp) hNondegenerate
  exact ⟨Q, hQ, τ, hIrreducible, hUnitary, hLimit, hNondegenerate⟩

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

open Classical in
/-- On a connected slice the prescribed limit, regularity and the signed numerator
give the nonzero coefficient at the genuine character. -/
theorem cartanConnectedSingularOccurrence :
    CartanConnectedSingularOccurrenceReductionStatement.{u, v, w} R := by
  intro hHC hNumerator hExp hRank hR hI hExist hConn h hh P hP μ hμ η hη hNo lam hLam hSingular
  let S := R.zeroReductive hI
  let t₀ := R.zeroCartanSubalgebra hI h
  let t := S.identityComponentCartanSubalgebra t₀
  let lam₀ := R.zeroCartanIdentityComponentRestriction hI h lam
  obtain ⟨Q, hQ, τ, hIrreducible, hUnitary, hLimit, hNondegenerate⟩ :=
    R.exists_identityComponentZeroCartanLimit_of_singularRhoCoverDifferential
      hI h hRank hExist hR hh hP hη hNo hLam hSingular
  let _ : ConnectedSpace R.zeroGroup := hConn
  let σ := τ.extendFromIdentityComponent
  let χ : R.splitComponent →* ℂˣ := 1
  have hχ : Continuous χ := continuous_const
  have hχVal : Continuous fun a => (χ a : ℂ) := Units.continuous_val.comp hχ
  let δ := R.extendRepresentation hI χ hχVal σ
  have hRestrict : δ.restrict R.zeroGroup = σ := by
    change (R.extendRepresentation hI χ hχVal σ).restrict R.zeroGroup = σ
    have hAction : ((R.extendRepresentation hI χ hχVal σ).restrict R.zeroGroup).action =
        σ.action := by
      ext g x
      change (χ (R.splitProjection hI (g : G)) : ℂ)⁻¹ • σ.action (R.zeroProjection hI (g : G)) x =
        σ.action g x
      rw [splitProjection_zeroGroup, zeroProjection_zeroGroup, map_one, Units.val_one, inv_one,
        one_smul]
    generalize hσ : σ = σ' at hAction ⊢
    cases σ'
    unfold HilbertRepresentation.restrict RealReductiveGroup.extendRepresentation
    congr 1
  have hLimitModulo : R.IsNondegenerateLimitModuloSplit hI χ δ := by
    refine ⟨hχ, fun a x => ?_, ?_⟩
    · rw [Units.val_inv_eq_inv_val]
      exact R.extendRepresentation_action_splitComponent hI χ hχVal σ a x
    · rw [hRestrict]
      exact S.isNondegenerateLimit_extendFromIdentityComponent hIrreducible hLimit hNondegenerate
  obtain ⟨Θ, hΘ, -⟩ := exists_regularCharacter_of_isIrreducible_isUnitary_restrict
    hHC hI μ hμ δ χ
      (hRestrict ▸ τ.isIrreducible_extendFromIdentityComponent hIrreducible)
      (hRestrict ▸ τ.isUnitary_extendFromIdentityComponent hUnitary)
  let Δ := R.zeroCartanIdentityComponentRestriction hI h '' (Q : Set (h →ₗ[ℝ] ℂ))
  have hLimit' : S.identityComponent.IsLimitOfDiscreteSeries t lam₀ Δ
      ((δ.restrict R.zeroGroup).restrict (Subgroup.connectedComponentOfOne R.zeroGroup)) := by
    rw [hRestrict]
    change S.identityComponent.IsLimitOfDiscreteSeries t lam₀ Δ
      (τ.extendFromIdentityComponent.restrict (Subgroup.connectedComponentOfOne R.zeroGroup))
    rw [τ.restrict_extendFromIdentityComponent]
    exact hLimit
  obtain ⟨lam', hMatch, ψ, hψ, hLam', hExpansion⟩ :=
    hNumerator hRank hR h hh P hP μ hμ hConn δ χ Θ (.inr hLimitModulo) hΘ t lam₀ Δ hLimit'
      (fun X => ⟨R.zeroCartanIdentityComponentInclusion hI h X,
        (R.coe_zeroCartanIdentityComponentInclusion hI h X).symm⟩)
      Q hQ (R.mem_image_zeroCartanIdentityComponentRestriction_iff hI h Q)
  have hAgree (Y : R.cartanZeroLieAlgebra h) :
      lam (R.cartanZeroToCartan h Y) = lam' (R.cartanZeroToCartan h Y) := by
    let Y' := R.cartanZeroToCartan h Y
    obtain ⟨X, hX⟩ := R.exists_zeroLieInclusion_eq hI (cartanZeroToCartan_mem_lieZeroGroup Y)
    have hXt : X ∈ t₀ := by
      change R.zeroLieInclusion hI X ∈ h
      rw [hX]
      exact Y'.property
    let Z := S.identityComponentCartanEquiv t₀ ⟨X, hXt⟩
    have hZY : ((Z : S.identityComponent.lieAlgebra) : A) = ((Y' : R.lieAlgebra) : A) :=
      (S.coe_lieEquivToIdentityComponent X).trans
        ((R.coe_zeroLieInclusion hI X).symm.trans (congrArg Subtype.val hX))
    exact (R.zeroCartanIdentityComponentRestriction_apply_of_eq hI h lam Z Y' hZY).symm.trans
      (hMatch Z Y' hZY)
  have hψ_eq : η = ψ := eq_rhoCoverCharacter_of_isRhoCoverDifferential hη hψ hLam hLam'
    hAgree (fun b => by obtain ⟨Y, hY⟩ := hExp hConn h hh b b.property; exact ⟨Y, hY.symm⟩)
  subst ψ
  have : Finite (R.cartanWeylGroup h) := R.finite_cartanWeylGroup_of_thetaStable hI hh.1
  refine ⟨δ, χ, Θ, hLimitModulo, hΘ,
    R.exists_rhoCoverCoefficient_of_weylAlternatingExpansion h hI hh hP hη.1 hExpansion ?_ hNo⟩
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

end Langlands.RealReductive
