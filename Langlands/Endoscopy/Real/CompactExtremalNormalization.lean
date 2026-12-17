import Langlands.Endoscopy.Real.CompactExtremalPhase
import Langlands.Endoscopy.Real.LocalFormProduct

/-! # Recovering the local multiplier from the extremal compact coefficient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.CompactExtremal

open Filter Topology

universe u
variable {n : ℕ}

/-- Joint recovery by the same sequence of available tests at each regular point. -/
def ChartLimits (P : LocalFormPair.{u}) (χ S : Point n → ℂ) : Prop :=
  ∀ z, Regular z → ∃ f : ℕ → P.Test,
    Tendsto (fun j => P.twisted (f j)) atTop (𝓝 (χ z)) ∧
    Tendsto (fun j => P.stable (f j)) atTop (𝓝 (S z))

theorem ChartLimits.proportional {P : LocalFormPair.{u}} {χ S : Point n → ℂ}
    (h : ChartLimits P χ S) {c : ℂ} (hc : P.twisted = c • P.stable) :
    ∀ z, Regular z → χ z = c * S z := by
  intro z hz
  obtain ⟨f, hχ, hS⟩ := h z hz
  rw [hc] at hχ
  exact tendsto_nhds_unique hχ (tendsto_const_nhds.mul hS)

/-- The original multiplier, equality on all tests, and a test suitable for cancellation. -/
def Normalized (P : LocalFormPair.{u}) (c : ℂ) : Prop :=
  c = 1 ∧ P.twisted = P.stable ∧ P.HasNonzeroTest

/-- The comparison uses the spectral product and the regular geometric formula
    separately. No restriction on the complex multiplier is needed. -/
theorem normalize (hs : SeriesStatement) (hw : WallExtensionStatement) (hp : PolynomialStatement)
    {m : Weight n} (hsep : Separated m (clearingPower n))
    {a : Weight n → ℂ} (ha : Supported m a) (hg : Growth a) (hrank : a m = jacquetProduct m)
    {P : LocalFormPair.{u}} {χ S : Point n → ℂ} (hr : RegularRestriction a χ)
    (ht : ChartLimits P χ S) (hgeom : ∀ z, Regular z → S z = torusPhase m * regularRatio m z)
    {c : ℂ} (hc : P.twisted = c • P.stable) : Normalized P c := by
  obtain ⟨hspec, hgeomCoeff⟩ := coefficients hsep a ha
  have unique : ∀ q : ℂ, P.twisted = q • P.stable → q = 1 := by
    intro q hq
    have hreg : ∀ z, Regular z → χ z = q * torusPhase m * regularRatio m z := by
      intro z hz
      rw [ht.proportional hq z hz, hgeom z hz, mul_assoc]
    have he := compareCoefficients hs hw hp m a χ _ hg hr hreg (m + rho n)
    rw [hspec, hrank, phase_identity hsep.strictAnti, hgeomCoeff, mul_one] at he
    exact mul_right_cancel₀ (torusPhase_ne_zero m) (he.symm.trans (one_mul _).symm)
  have h1 := unique c hc
  refine ⟨h1, by rw [hc, h1, one_smul], ?_⟩
  by_contra hno
  apply zero_ne_one (unique 0 ?_)
  rw [hc]
  ext x
  have hx : P.stable x = 0 := by_contra fun h => hno ⟨x, h⟩
  simp [hx]

/-- Two singleton blocks with odd gap at least 25. -/
theorem normalize_mixed (hs : SeriesStatement) (hw : WallExtensionStatement)
    (hp : PolynomialStatement) {m : Weight 2} (k : ℤ) (hk : m 0 - m 1 = 2*k + 1) (hl : 12 ≤ k)
    {a : Weight 2 → ℂ} (ha : Supported m a) (hg : Growth a) (hrank : a m = jacquetProduct m)
    {P : LocalFormPair.{u}} {χ S : Point 2 → ℂ} (hr : RegularRestriction a χ)
    (ht : ChartLimits P χ S) (hgeom : ∀ z, Regular z → S z = torusPhase m * regularRatio m z)
    {c : ℂ} (hc : P.twisted = c • P.stable) :
    Normalized P c ∧ a m = (-1 : ℂ) ^ k * (-Complex.I) ∧ torusPhase m ^ 2 = -1 := by
  obtain ⟨hsep, _, _, hsq⟩ := mixed_coefficient k hk hl a ha hrank
  exact ⟨normalize hs hw hp hsep ha hg hrank hr ht hgeom hc,
    hrank.trans (mixed_phase hsep.strictAnti k hk).1, hsq⟩

end Langlands.Endoscopy.Real.CompactExtremal
