import Langlands.Representation.RealReductive.DiscreteSeriesCompactCartanCharacterReductionProof
import Langlands.Representation.RealReductive.EllipticCartanConstituentFormula
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.IdentityComponentConstituentTraceClass
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionProof
import Langlands.Representation.RealReductive.ReductiveRealizationCompactCartanFormula

/-! # The discrete-series compact Cartan formula on a full norm-one slice -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every irreducible discrete series at a given Haar measure has a regular character
for the trivial split character and a compact Cartan character formula. -/
def HasDiscreteSeriesCompactCartanCharacterFormulas (S : RealReductiveGroup A G)
    [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup]
    (𝔱 : LieSubalgebra ℝ S.lieAlgebra) (ν : Measure S.zeroGroup) : Prop :=
  ∀ σ : HilbertRepresentation.{v, w} G, σ.IsIrreducible → IsDiscreteSeries S σ ν →
    ∃ (θ : S.zeroGroup → ℂ) (lam : 𝔱 →ₗ[ℝ] ℂ) (Δ : Set (𝔱 →ₗ[ℝ] ℂ)),
      IsRegularCharacterFunction σ (1 : S.splitComponent →* ℂˣ) ν θ ∧
      S.IsPositiveSystem 𝔱 Δ ∧ S.IsCompactCartanCharacterFormula 𝔱 lam Δ θ

set_option maxHeartbeats 1300000 in
/-- On a connected group with a compact Cartan, the compact Cartan formula on its norm-one
subgroup transports to the original group. -/
theorem hasDiscreteSeriesCompactCartanCharacterFormulas_of_slice
    (S : RealReductiveGroup A G) [ConnectedSpace G]
    [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup]
    (hI : S.IsInnerType) (hFormula : DiscreteSeriesCompactCartanCharacterStatement.{u, v, w} S)
    {𝔱 : LieSubalgebra ℝ S.lieAlgebra} (h𝔱 : S.IsCompactCartan 𝔱)
    (ν : Measure S.zeroGroup) [ν.IsHaarMeasure] :
    S.HasDiscreteSeriesCompactCartanCharacterFormulas.{u, v, w} 𝔱 ν := by
  intro σ hirr hdisc
  let T := S.zeroReductive hI
  let : MeasurableSpace T.zeroGroup := borel _
  let : BorelSpace T.zeroGroup := ⟨rfl⟩
  have htop := S.zeroGroup_eq_top_of_isCompactCartan h𝔱
  let e := S.fullSliceEquiv htop
  have he (g : S.zeroGroup) : S.toUnits (e g) = T.toUnits g := rfl
  have hconn : ConnectedSpace S.zeroGroup := e.symm.surjective.connectedSpace e.symm.continuous
  have hscalar (a : S.splitComponent) (x : σ.Space) :
      σ.action (a : G) x = (↑(((1 : S.splitComponent →* ℂˣ) a)⁻¹) : ℂ) • x := by
    have ha : (a : G) = 1 := S.eq_one_of_mem_zeroGroup_of_mem_splitComponent hI
      (htop.symm ▸ Subgroup.mem_top _) a.property
    simp [ha]
  let 𝔱₀ := 𝔱.comap (S.zeroLieInclusion hI)
  have h𝔱₀ : T.IsCompactCartan 𝔱₀ := isCompactCartan_comap hI h𝔱.isEllipticCartan
  obtain ⟨lam, ν₀, θ, _, hpar, hθ, hθformula, _⟩ := hFormula hI hconn ν inferInstance 𝔱₀ h𝔱₀
    σ 1 hirr hdisc continuous_const hscalar
  let Δ := T.positiveRootsOfForm 𝔱₀ lam
  have hΔ : T.IsPositiveSystem 𝔱₀ Δ := (compactCartanCharacterData T 𝔱₀ h𝔱₀).2.2.2.1 lam hpar.2.2.1
  have hθ₀ : T.IsCompactCartanCharacterFormula 𝔱₀ lam Δ
      ((θ ∘ e.symm) ∘ e ∘ Subtype.val) := by
    have heθ : (θ ∘ e.symm) ∘ e ∘ Subtype.val = fun g : T.zeroGroup => θ (g : S.zeroGroup) := by
      funext g
      exact congrArg θ (e.symm_apply_apply (g : S.zeroGroup))
    rw [heθ]
    exact (T.isDiscreteSeriesCharacterFormula_iff 𝔱₀ lam _).mp hθformula
  have hθ' := T.isCompactCartanCharacterFormula_toUnitsEquiv S e he 𝔱₀ rfl
    (S.zeroGroup_zeroReductive hI) h𝔱₀ hθ₀
  have hΔ' := T.isPositiveSystem_cartanFormEquivOfToUnitsEquiv S e he 𝔱₀ hΔ
  let l := T.lieAlgEquivOfToUnitsEquiv e S he
  have hl (Y : T.lieAlgebra) : l Y = S.zeroLieInclusion hI Y := Subtype.ext rfl
  have himage : T.subalgebraOfToUnitsEquiv S e he 𝔱₀ = 𝔱 := by
    ext X
    obtain ⟨Y, rfl⟩ := l.surjective X
    change (∃ Z ∈ 𝔱₀, l Z = l Y) ↔ l Y ∈ 𝔱
    constructor
    · rintro ⟨Z, hZ, hZY⟩
      rw [← hZY, hl]
      exact hZ
    · intro hY
      refine ⟨Y, ?_, rfl⟩
      change S.zeroLieInclusion hI Y ∈ 𝔱
      rwa [← hl]
  have heθ : (θ ∘ e.symm) ∘ Subtype.val = θ := by
    funext g
    exact congrArg θ (e.symm_apply_apply g)
  rw [heθ] at hθ'
  rw [← himage]
  exact ⟨θ, _, _, hθ, hΔ', hθ'⟩

/-- The parametrization of discrete series on the norm-one group supplies the
compact Cartan formulas on a connected group with a compact Cartan. -/
theorem hasDiscreteSeriesCompactCartanCharacterFormulas_of_parametrization
    (S : RealReductiveGroup A G) [ConnectedSpace G]
    [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup]
    (hI : S.IsInnerType) (hParam : DiscreteSeriesParametrizationStatement.{u, v, w} S)
    {𝔱 : LieSubalgebra ℝ S.lieAlgebra} (h𝔱 : S.IsCompactCartan 𝔱)
    (ν : Measure S.zeroGroup) [ν.IsHaarMeasure] :
    S.HasDiscreteSeriesCompactCartanCharacterFormulas.{u, v, w} 𝔱 ν :=
  S.hasDiscreteSeriesCompactCartanCharacterFormulas_of_slice hI
    (discreteSeriesCompactCartanCharacterReduction A G S hParam) h𝔱 ν

set_option maxHeartbeats 1400000 in
/-- The compact Cartan formula on the norm-one subgroup of the identity component
gives the ambient Weyl expansion for a discrete series modulo the split component. -/
theorem exists_weylAlternatingExpansion_of_discreteSeries_of_slice
    {R : RealReductiveGroup A G} (hconn : R.IsConnectedRealPoints) (hI : R.IsInnerType)
    (hFormula : DiscreteSeriesCompactCartanCharacterStatement.{u, v, w}
      (R.zeroReductive hI).identityComponent)
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (hell : R.IsEllipticCartan 𝔥)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ}
    {Θ : R.zeroGroup → ℂ} (hd : R.IsDiscreteSeriesModuloSplit μ χ δ)
    (hΘ : IsRegularCharacterFunction δ χ μ Θ) :
    ∃ (η : R.rhoCover 𝔥 P →* ℂˣ) (c : ℂ),
      R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η c := by
  let R₀ := R.zeroReductive hI
  let S := R₀.identityComponent
  let 𝔱 := R₀.identityComponentCartan (R.zeroCartanSubalgebra hI 𝔥)
  let ν := (R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype
  let : ν.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentSlice hI μ
  let : ConnectedSpace (Subgroup.connectedComponentOfOne R.zeroGroup) :=
    connectedSpace_connectedComponentOfOne R.zeroGroup
  have hS : S.IsInnerType := Bridge.isInnerType_identityComponent R₀ (R.zeroReductive_isInnerType hI)
  have h𝔱 : S.IsCompactCartan 𝔱 := R₀.isCompactCartan_identityComponentCartan
    (R.zeroCartanSubalgebra hI 𝔥) (R.isCompactCartan_zeroCartanSubalgebra hI hell)
  obtain ⟨C, hC, hstab, hirrC, _, _, hdisc⟩ :=
    R.exists_discreteSeries_on_zeroGroupIdentityComponent hI hd
  have hirr : (δ.restrict R.zeroGroup).IsIrreducible :=
    (R.isIrreducible_iff_restrict hI χ δ
      (by simpa only [Units.val_inv_eq_inv_val] using hd.2.2.2)).mp hd.1
  have hne : C ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hirrC.1
  obtain ⟨θ, lam, Δ, hθ, hΔ, hθformula⟩ :=
    S.hasDiscreteSeriesCompactCartanCharacterFormulas_of_slice hS hFormula h𝔱 ν _ hirrC hdisc
  exact exists_weylAlternatingExpansion_of_compactCartan_constituent hI hconn hell hP
    hd.2.2.1 hΘ hd.2.1.1 hirr C hC hne hstab hθ hΔ hθformula

end Langlands.RealReductive.RealReductiveGroup
