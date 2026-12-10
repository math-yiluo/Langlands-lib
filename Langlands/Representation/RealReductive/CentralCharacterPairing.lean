import Langlands.Representation.RealReductive.DiscreteSeriesInfinitesimalCharacterReductionProof
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.NormalizedInverseCoefficient
import Langlands.Representation.RealReductive.ZeroGroupTestFunction

/-! # Central covariance of coefficients and character pairings -/

noncomputable section

open Filter MeasureTheory Set
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open scoped ContDiff InnerProductSpace Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Inverting the group variable exchanges the scalar action and the covariance of the
diagonal coefficient. -/
theorem normalizedInverseCoefficient_mul
    (π : HilbertRepresentation.{v, w} G) (x : π.Space) (d : ℝ)
    {Z : Subgroup R.zeroGroup} (κ : Z →* ℂˣ)
    (hκ : ∀ (z : Z) (y : π.Space), π.action ((z : R.zeroGroup) : G) y = (κ z : ℂ)⁻¹ • y)
    (z : Z) (g : R.zeroGroup) :
    R.normalizedInverseCoefficient π x d ((z : R.zeroGroup) * g) =
      (κ z : ℂ) * R.normalizedInverseCoefficient π x d g := by
  have hz : π.action (((z : R.zeroGroup) : G)⁻¹) x = (κ z : ℂ) • x := by
    simpa only [Subgroup.coe_inv, map_inv, Units.val_inv_eq_inv_val, inv_inv] using hκ z⁻¹ x
  simp only [normalizedInverseCoefficient, Subgroup.coe_mul, mul_inv_rev, map_mul,
    mul_apply_eq_comp, hz, map_smul, inner_smul_right]
  ring

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v, w} G}
  {χ : R.splitComponent →* ℂˣ} {Θ : R.zeroGroup → ℂ}

/-- If an element of the norm-one group acts by a scalar, its left translation multiplies
the regular trace representative by that scalar almost everywhere. -/
theorem ae_regularCharacter_mul (hI : R.IsInnerType) (hχ : Continuous χ)
    (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (z : R.zeroGroup) (s : ℂ) (hz : ∀ x : π.Space, π.action (z : G) x = s • x) :
    (fun g => Θ (z * g)) =ᵐ[μ] fun g => s * Θ g := by
  let S := R.zeroReductive hI
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let : ChartedSpace S.lieAlgebra R.zeroGroup := S.expChartedSpace
  let : LieGroup 𝓘(ℝ, S.lieAlgebra) ∞ R.zeroGroup := S.lieGroup ∞
  let : T2Space R.zeroGroup := S.isEmbedding.t2Space
  let : SecondCountableTopology R.zeroGroup :=
    (Units.isOpenEmbedding_val.isEmbedding.comp S.isEmbedding).secondCountableTopology
  let : LocallyCompactSpace R.zeroGroup :=
    ChartedSpace.locallyCompactSpace S.lieAlgebra R.zeroGroup
  let hcχ : Continuous fun a : R.splitComponent => (χ a : ℂ) :=
    Units.continuous_val.comp hχ
  have htest (f : ManifoldTestFunction 𝓘(ℝ, S.lieAlgebra) R.zeroGroup) :
      R.extendTestFunction hI χ f ∈ TestFunction R χ := by
    apply R.extendTestFunction_mem_testFunction hI χ hcχ
    refine ⟨f.contMDiff, f.hasCompactSupport.comp_homeomorph (R.zeroGroupHomeomorph hI), ?_⟩
    intro a g
    have htrivial (a₀ : R.zeroGroup) (hm : a₀ ∈ (R.zeroReductive hI).splitComponent) :
        a₀ = 1 := by
      simpa only [R.zeroReductive_splitComponent hI, Subgroup.mem_bot] using hm
    have ha : a = 1 := Subtype.ext (htrivial _ a.property)
    simp [ha]
  have hext (f : ManifoldTestFunction 𝓘(ℝ, S.lieAlgebra) R.zeroGroup) (g : R.zeroGroup) :
      R.extendTestFunction hI χ f (g : G) = (f : R.zeroGroup → ℂ) g :=
    congrFun (R.extendTestFunction_restrict hI χ (f : R.zeroGroup → ℂ)) g
  have hprod (f : ManifoldTestFunction 𝓘(ℝ, S.lieAlgebra) R.zeroGroup) :
      Integrable (fun g => (f : R.zeroGroup → ℂ) g * Θ g) μ := by
    simpa only [hext] using hΘ.2.1 _ (htest f)
  have hD : LocallyIntegrable Θ μ := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    obtain ⟨U, hU, hKU, _⟩ := exists_isOpen_superset_and_isCompact_closure hK
    obtain ⟨φ, hφ, _, hsupp, hval⟩ :=
      exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, S.lieAlgebra) (n := ⊤)
        hU hK.isClosed hKU
    have hφcompact : HasCompactSupport φ := by
      change IsCompact (closure (Function.support φ))
      rwa [hsupp]
    let f : ManifoldTestFunction 𝓘(ℝ, S.lieAlgebra) R.zeroGroup :=
      ⟨fun g => φ g, Complex.ofRealCLM.contDiff.contMDiff.comp hφ,
        hφcompact.comp_left Complex.ofReal_zero⟩
    refine (hprod f).integrableOn.congr_fun (fun g hg => ?_) hK.measurableSet
    simp [f, (hval g).mp hg]
  have hTc (f : ManifoldTestFunction 𝓘(ℝ, S.lieAlgebra) R.zeroGroup) :
      ∃ T : π.Space →L[ℂ] π.Space, IsTraceClass T ∧
        operatorTrace T = (∫ g, (f : R.zeroGroup → ℂ) g * Θ g ∂μ) ∧
        ∀ x : π.Space,
          T x = ∫ g, (f : R.zeroGroup → ℂ) g • π.action (g : G) x ∂μ := by
    obtain ⟨T, hT, ht, hI⟩ := hΘ.2.2 _ (htest f)
    exact ⟨T, hT, by simpa only [hext] using ht,
      fun x => by simpa only [hext] using (hI x).2⟩
  have htranslate (f : ManifoldTestFunction 𝓘(ℝ, S.lieAlgebra) R.zeroGroup) :
      (∫ g, (f : R.zeroGroup → ℂ) g * Θ (z * g) ∂μ) =
        ∫ g, (f : R.zeroGroup → ℂ) g * (s * Θ g) ∂μ := by
    let fz : ManifoldTestFunction 𝓘(ℝ, S.lieAlgebra) R.zeroGroup :=
      ⟨fun g => (f : R.zeroGroup → ℂ) (z⁻¹ * g),
        f.contMDiff.comp (contMDiff_const.mul contMDiff_id),
        f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft z⁻¹)⟩
    obtain ⟨T, hT, ht, hI⟩ := hTc f
    obtain ⟨Tz, _, htz, hIz⟩ := hTc fz
    have hTz : Tz = s • T := by
      ext x
      rw [hIz, smul_apply, hI, ← integral_smul,
        ← integral_mul_left_eq_self (fun g => (fz : R.zeroGroup → ℂ) g • π.action (g : G) x) z]
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      simp only [fz, inv_mul_cancel_left, Subgroup.coe_mul, map_mul,
        mul_apply_eq_comp, hz, smul_comm s]
    calc
      _ = ∫ g, (fz : R.zeroGroup → ℂ) g * Θ g ∂μ := by
        simpa only [fz, inv_mul_cancel_left] using
          integral_mul_left_eq_self (μ := μ) (fun g => (fz : R.zeroGroup → ℂ) g * Θ g) z
      _ = operatorTrace Tz := htz.symm
      _ = s * operatorTrace T := by rw [hTz, operatorTrace_smul s T hT]
      _ = _ := by
        rw [ht, ← integral_const_mul]
        simp only [mul_left_comm s]
  have hleft : LocallyIntegrable (fun g => Θ (z * g)) μ := by
    change LocallyIntegrable (Θ ∘ Homeomorph.mulLeft z) μ
    apply (locallyIntegrable_map_homeomorph (Homeomorph.mulLeft z)).mp
    change LocallyIntegrable Θ (Measure.map (fun g => z * g) μ)
    rwa [(measurePreserving_mul_left μ z).map_eq]
  apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, S.lieAlgebra) hleft (hD.smul s)
  intro f hf hcompact
  let fℂ : ManifoldTestFunction 𝓘(ℝ, S.lieAlgebra) R.zeroGroup :=
    ⟨fun g => (f g : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hf,
      hcompact.comp_left Complex.ofReal_zero⟩
  simpa only [fℂ, Complex.real_smul, Pi.smul_apply, smul_eq_mul] using htranslate fℂ

/-- Haar invariance forces a pairing to vanish when the two scalars at a central
element have product different from one. -/
theorem integral_mul_regularCharacter_eq_zero_of_ne
    (hI : R.IsInnerType) (hχ : Continuous χ) (hΘ : IsRegularCharacterFunction π χ μ Θ)
    {f : R.zeroGroup → ℂ} {z : R.zeroGroup} {r s : ℂ}
    (hf : ∀ g, f (z * g) = r * f g) (hs : ∀ x : π.Space, π.action (z : G) x = s • x)
    (hne : r * s ≠ 1) : (∫ g, f g * Θ g ∂μ) = 0 := by
  have hv := ae_regularCharacter_mul hI hχ hΘ z s hs
  have h : (∫ g, f g * Θ g ∂μ) = (r * s) * (∫ g, f g * Θ g ∂μ) := calc
    _ = ∫ g, f (z * g) * Θ (z * g) ∂μ :=
      (integral_mul_left_eq_self (fun g => f g * Θ g) z).symm
    _ = ∫ g, (r * s) * (f g * Θ g) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hv] with g hg
      rw [hf]
      change Θ (z * g) = s * Θ g at hg
      rw [hg]
      ring
    _ = _ := integral_const_mul _ _
  have hzero : (r * s - 1) * (∫ g, f g * Θ g ∂μ) = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- A function covariant under a central subgroup pairs to zero with a regular character
whose scalar action on that subgroup differs from the inverse covariance. -/
theorem integral_mul_temperedCharacter_eq_zero_of_central_mismatch
    (hI : R.IsInnerType) (hχ : Continuous χ)
    (hirr : π.IsIrreducible) (htempered : IsTempered R π μ)
    (hsplit : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x)
    (hΘ : IsRegularCharacterFunction π χ μ Θ)
    {Z : Subgroup R.zeroGroup} (hZ : Z ≤ (Subgroup.center G).comap R.zeroGroup.subtype)
    (κ : Z →* ℂˣ) {f : R.zeroGroup → ℂ}
    (hf : ∀ (z : Z) (g : R.zeroGroup), f ((z : R.zeroGroup) * g) = (κ z : ℂ) * f g)
    (hmismatch : ¬ ∀ (z : Z) (x : π.Space),
      π.action ((z : R.zeroGroup) : G) x = (κ z : ℂ)⁻¹ • x) :
    (∫ g, f g * Θ g ∂μ) = 0 := by
  have hadm := isAdmissibleLC_of_isUnitaryOnZeroGroup R hI π hirr htempered.1 χ⁻¹
    (fun a x => by simpa using hsplit a x)
  obtain ⟨ωg, _, hω⟩ :=
    (irreducibleAdmissibleCharacters 𝔸 G R π.toFrechet hirr hadm).1
  push Not at hmismatch
  obtain ⟨z, x, hx⟩ := hmismatch
  let zc : Subgroup.center G := ⟨((z : R.zeroGroup) : G), hZ z.property⟩
  have hs : ∀ y : π.Space, π.action ((z : R.zeroGroup) : G) y = (ωg zc : ℂ) • y :=
    hω zc
  refine integral_mul_regularCharacter_eq_zero_of_ne hI hχ hΘ (hf z) hs ?_
  intro he
  apply hx
  rw [hs]
  have he' : (ωg zc : ℂ) = (κ z : ℂ)⁻¹ := by
    apply mul_left_cancel₀ (Units.ne_zero (κ z))
    rw [he, mul_inv_cancel₀ (Units.ne_zero (κ z))]
  rw [he']

end Langlands.RealReductive.RealReductiveGroup
