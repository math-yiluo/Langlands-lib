import Langlands.Representation.RealReductive.CartanConnectedRegularOccurrenceReductionStatement
import Langlands.Representation.RealReductive.CartanOccurrenceCoefficient
import Langlands.Representation.RealReductive.CartanWeylFinite
import Langlands.Representation.RealReductive.CartanZeroDominantParameter
import Langlands.Representation.RealReductive.CompactCentreTemperedProof
import Langlands.Representation.RealReductive.CompactCentreTraceTransferProof
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

private theorem restrict_extendRepresentation_eq (hI : R.IsInnerType)
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous fun a => (χ a : ℂ))
    (σ : HilbertRepresentation.{v, w} R.zeroGroup) :
    (R.extendRepresentation hI χ hχ σ).restrict R.zeroGroup = σ := by
  have hact : ((R.extendRepresentation hI χ hχ σ).restrict R.zeroGroup).action = σ.action := by
    ext m x
    change (χ (R.splitProjection hI (m : G)) : ℂ)⁻¹ • σ.action (R.zeroProjection hI (m : G)) x =
      σ.action m x
    rw [splitProjection_zeroGroup, zeroProjection_zeroGroup, map_one, Units.val_one, inv_one,
      one_smul]
  cases σ
  unfold HilbertRepresentation.restrict RealReductiveGroup.extendRepresentation
  congr 1

private theorem exists_zeroCartan_coe_eq (hI : R.IsInnerType)
    {h : LieSubalgebra ℝ R.lieAlgebra} (Y : R.cartanZeroLieAlgebra h) :
    ∃ X : R.zeroCartanSubalgebra hI h,
      ((X : (R.zeroReductive hI).lieAlgebra) : A) = ((R.cartanZeroToCartan h Y : R.lieAlgebra) : A) := by
  have hY : ((R.cartanZeroToCartan h Y : R.lieAlgebra) : A) = (Y : A) :=
    congrArg Subtype.val
      ((LinearEquiv.ofInjective (R.cartanInclusion h) (R.cartanInclusion_injective h)).apply_symm_apply
        ⟨Y, Y.property.1⟩)
  have hz : (R.cartanZeroToCartan h Y : R.lieAlgebra) ∈ R.lieZeroGroup := by
    rw [← R.range_zeroLieAlgebraInclusion]
    exact ⟨⟨Y, Y.property.2⟩, Subtype.ext hY.symm⟩
  obtain ⟨X, hX⟩ := R.exists_zeroLieInclusion_eq hI hz
  have hx : X ∈ R.zeroCartanSubalgebra hI h := by
    change R.zeroLieInclusion hI X ∈ h
    rw [hX]
    exact (R.cartanZeroToCartan h Y).property
  exact ⟨⟨X, hx⟩, congrArg Subtype.val hX⟩

open Classical in
/-- In the regular case on a connected slice, the parametrization, the signed numerator
and exponential generation imply occurrence of the prescribed genuine character. -/
theorem cartanConnectedRegularOccurrence :
    CartanConnectedRegularOccurrenceReductionStatement.{u, v, w} R := by
  intro hParam hNumerator hExp hR hConn h hh P hP μ hμ η hη hNoNegativeStabilizer lam hLam hReg
  let hI := connectedRealPointsInnerType A G R hR
  let S := R.zeroReductive hI
  let t := R.zeroCartanSubalgebra hI h
  let lam₀ := lam.comp (R.zeroCartanInclusion hI h).toLinearMap
  let : MeasurableSpace S.zeroGroup := borel _
  let : BorelSpace S.zeroGroup := ⟨rfl⟩
  let e := R.zeroGroupContinuousMulEquiv hI
  let μ₀ := μ.map e.symm
  have hμ₀ : μ₀.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ e.symm
  have hmap : μ₀.map Subtype.val = μ := by
    change (μ.map e.symm).map e = μ
    have he : Measurable (e : S.zeroGroup → R.zeroGroup) := e.continuous.measurable
    have heInv : Measurable (e.symm : R.zeroGroup → S.zeroGroup) := e.symm.continuous.measurable
    rw [Measure.map_map he heInv]
    have hid : (e : S.zeroGroup → R.zeroGroup) ∘ e.symm = id := funext e.apply_symm_apply
    rw [hid, Measure.map_id]
  have ht : S.IsCompactCartan t := R.isCompactCartan_zeroCartanSubalgebra hI hh
  have hReg₀ : S.IsRegularParameter t lam₀ :=
    (R.isRegularParameter_zeroCartanRootRestriction_iff hI hh.1.1 lam).2 hReg
  obtain ⟨X, -, hX, hDom, -, -, hIntegral⟩ :=
    R.exists_dominant_zeroCartan_of_isRhoCoverDifferential hI hR hh hP hη hLam
  have hHarishChandra : S.IsHarishChandraParameter t lam₀ :=
    ⟨S.positiveRootsOf t X, ⟨X, hX, rfl⟩, hDom, hIntegral⟩
  obtain ⟨-, hExists, -, -, -⟩ := hParam hI hConn μ₀ hμ₀ t ht
  obtain ⟨σ, hσ⟩ := hExists lam₀ ⟨hHarishChandra, hReg₀⟩
  let χ : R.splitComponent →* ℂˣ := 1
  have hχ : Continuous χ := continuous_const
  have hχVal : Continuous fun a => (χ a : ℂ) := Units.continuous_val.comp hχ
  let δ := R.extendRepresentation hI χ hχVal σ
  have hRestrict : δ.restrict R.zeroGroup = σ := restrict_extendRepresentation_eq hI hχVal σ
  have hact (a : R.splitComponent) (x : δ.Space) :
      δ.action (a : G) x = (χ a : ℂ)⁻¹ • x :=
    R.extendRepresentation_action_splitComponent hI χ hχVal σ a x
  have hact' (a : R.splitComponent) (x : δ.Space) :
      δ.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x := by rw [hact, Units.val_inv_eq_inv_val]
  obtain ⟨⟨-, hsplit, -, -⟩, -, _, htest, -, htrace⟩ :=
    compactCentreTraceTransfer.{u, v, w} A G R hI χ hχVal
  have hirr : δ.IsIrreducible :=
    (R.isIrreducible_iff_restrict hI χ δ hact).2 (hRestrict ▸ hσ.2.2.2.2.1)
  have hds : IsDiscreteSeries R δ μ := ((compactCentreTempered.{u, v, w} A G R hI δ).2 μ μ₀
    hmap).2.mpr (hRestrict ▸ hσ.2.2.2.2.2.1)
  obtain ⟨χ₀, Θ₀, ⟨hΘc, hΘi, hΘt⟩, -⟩ := hσ.2.2.2.2.2.2
  have hχ₀ : χ₀ = 1 := by
    ext a
    have ha : a = 1 := Subtype.ext (Subgroup.mem_bot.mp (hsplit ▸ a.property))
    simp [ha]
  subst χ₀
  let Θ : R.zeroGroup → ℂ := Θ₀ ∘ e.symm
  have he : MeasurableEmbedding (Subtype.val : S.zeroGroup → R.zeroGroup) :=
    e.toHomeomorph.measurableEmbedding
  have hΘ : IsRegularCharacterFunction (R := R) δ χ μ Θ := by
    refine ⟨hΘc.comp e.symm.continuous.continuousOn (fun g hg => ?_), ?_, ?_⟩
    · change S.IsRegular (e (e.symm g))
      rw [e.apply_symm_apply]
      exact (R.isRegular_zeroReductive_iff hI g).mpr hg
    · intro f hf
      rw [← hmap, he.integrable_map_iff]
      exact hΘi (fun g => f g) (htest ⟨f, hf⟩)
    · intro f hf
      have hIntegralEq : ∫ g : R.zeroGroup, f (g : G) * Θ g ∂μ =
          ∫ g : S.zeroGroup, f ((g : R.zeroGroup) : G) * Θ₀ g ∂μ₀ := by
        rw [← hmap, he.integral_map]
        rfl
      rw [hIntegralEq]
      have htr := hΘt _ (htest ⟨f, hf⟩)
      rw [← hRestrict] at htr
      exact (htrace δ hact μ μ₀ hmap ⟨f, hf⟩ _).2 htr
  obtain ⟨Q, hQ, hRoots⟩ := exists_isCartanPositiveSystem_comap hI hh hP hReg₀
  have hσ' : S.IsDiscreteSeriesOfParameter t lam₀ μ₀ (δ.restrict R.zeroGroup) := by
    simpa only [hRestrict] using hσ
  obtain ⟨lam', hMatch, ψ, hψ, hLam', hExpansion⟩ :=
    hNumerator hR h hh P hP μ hμ hConn δ χ Θ hχ hact' hΘ t lam₀ μ₀ hσ'
      (fun X => ⟨R.zeroCartanInclusion hI h X, rfl⟩) Q hQ hRoots
  have hAgree (Y : R.cartanZeroLieAlgebra h) :
      lam (R.cartanZeroToCartan h Y) = lam' (R.cartanZeroToCartan h Y) := by
    obtain ⟨Z, hZ⟩ := exists_zeroCartan_coe_eq hI Y
    have hZ' : R.zeroCartanInclusion hI h Z = R.cartanZeroToCartan h Y :=
      Subtype.ext (Subtype.ext hZ)
    simpa only [lam₀, LinearMap.comp_apply, LieHom.coe_toLinearMap, hZ'] using hMatch Z _ hZ
  have hψ_eq : η = ψ := eq_rhoCoverCharacter_of_isRhoCoverDifferential hη hψ hLam hLam'
    hAgree (fun b => by obtain ⟨Y, hY⟩ := hExp hConn h hh b b.property; exact ⟨Y, hY.symm⟩)
  subst ψ
  have : Finite (R.cartanWeylGroup h) := R.finite_cartanWeylGroup_of_thetaStable hI hh.1
  refine ⟨δ, χ, Θ, ⟨hirr, hds, hχ, hact'⟩, hΘ,
    R.exists_rhoCoverCoefficient_of_weylAlternatingExpansion h hI hh hP hη.1 hExpansion ?_
      hNoNegativeStabilizer⟩
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

end Langlands.RealReductive
