import Langlands.Covering.KazhdanPatterson.KPComplexAdjacentContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexCharacterCocycle

/-! # The complex simple inverse on compact-finite flat values -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
  Langlands.NormalizedIntertwining Langlands.NormalizedIntertwining.Archimedean BlockShape
open Langlands.NormalizedIntertwining.Archimedean.ComplexAdjacent (SingletonSwapPresentation)

variable {m : ℕ} {i j : Fin (m + 1)}

local notation "V" => (Fin (m + 1) → ℂ)
local notation "G" => GeneralLinear (m + 1) ℂ
local notation "ΓD" => gammaComplex.denominator

private theorem kpComplexAdjacentScale_opposite (a b : ComplexCharacterData) :
    kpComplexAdjacentScale a b * kpComplexAdjacentScale b a = 1 := by
  have hAbs : (b.weight - a.weight).natAbs = (a.weight - b.weight).natAbs := by
    rw [← neg_sub, Int.natAbs_neg]
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  unfold kpComplexAdjacentScale
  rw [hAbs, mul_mul_mul_comm, ← mul_pow, ← pow_two, Complex.I_sq,
    ← zpow_natCast, ← zpow_add₀ hne, ← zpow_add₀ hne]
  by_cases hab : b.weight ≤ a.weight
  · rw [Int.natAbs_of_nonneg (sub_nonneg.mpr hab),
      show a.weight + b.weight + (a.weight - b.weight) = 2 * a.weight by ring,
      zpow_mul]
    norm_num
  · rw [← Int.natAbs_neg (a.weight - b.weight),
      Int.natAbs_of_nonneg (by omega : 0 ≤ -(a.weight - b.weight)),
      show a.weight + b.weight + -(a.weight - b.weight) = 2 * b.weight by ring,
      zpow_mul]
    norm_num

/-- The source half-plane determined by the effective root exponent. -/
def kpComplexAdjacentStrip (n : ℕ) (i j : Fin (m + 1)) (d : Fin (m + 1) → ComplexCharacterData) :
    Set V :=
  {s | -(1 : ℝ) / n < (s i - s j + ((d i).mul (d j).inverse).exponent).re}

/-- A continuation of the complex Gamma-normalized simple integral for a fixed
compact-finite input, transported from spectral parameter zero. -/
def IsKPComplexAdjacentFlatValue (n : ℕ) (i j : Fin (m + 1))
    {π : Blocks ℂ (singletons (m + 1))} (d : Fin (m + 1) → ComplexCharacterData)
    (f₀ : inducedKFinite π 0) (H : V → G → ℂ) : Prop :=
  let f := fun s => changeExponents (singletons (m + 1)) π 0 s f₀
  let χ := (d i).mul (d j).inverse
  let z := fun s : V => s i - s j + χ.exponent
  let t := fun s => z s + (χ.weight.natAbs : ℂ) / 2
  (∀ s, (f s).val ∈ principalSeries ℂ (m + 1)
    (kpComplexCharacterFamily (fun u => (d u).weight) (fun u => s u + (d u).exponent))) ∧
  (∀ g, DifferentiableOn ℂ (fun s => H s g) (kpComplexAdjacentStrip n i j d)) ∧
  ∀ s, 0 < (z s).re → ∀ g,
    ΓD (1 + n * t s) * H s g = ΓD (n * t s) *
      kpComplexIntertwiningIntegral (Equiv.swap i j) (f s).val g

set_option backward.isDefEq.respectTransparency false in
/-- At a regular parameter the simple continuation is a scalar multiple of the
meromorphic normalized presentation on the compact-finite induced module. -/
theorem IsKPComplexAdjacentFlatValue.eq_value {n : ℕ} (hn : 0 < n)
    (hij : j.val = i.val + 1) {π : Blocks ℂ (singletons (m + 1))}
    (hπ : ∀ u, (π u).IsIrreducibleAdmissible) {d : Fin (m + 1) → ComplexCharacterData}
    (hd : IsBlockParameters complexParameterSystem π (fun u => [d u]))
    (P : SingletonSwapPresentation i j π)
    (hP : IsNormalizedPresentation complexParameterSystem 1 (Equiv.swap i j) π P)
    {f₀ : inducedKFinite π 0} {H : V → G → ℂ}
    (hH : IsKPComplexAdjacentFlatValue n i j d f₀ H) {s : V}
    (hs : s ∈ kpComplexAdjacentStrip n i j d) (hPs : P.IsRegularAt s) :
    H s = (n / kpComplexAdjacentScale (d i) (d j)) •
      ((P.value s).val (changeExponents (singletons (m + 1)) π 0 s f₀)).val := by
  funext g
  let f := changeExponents (singletons (m + 1)) π 0 s f₀
  let α := kpComplexAdjacentScale (d i) (d j)
  have hα : α ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num))
    (pow_ne_zero _ Complex.I_ne_zero)
  have hc := kpComplexAdjacentContinuation n m hn hij π hπ d hd P hP f₀ hH.1 g
    (fun t => H t g) (hH.2.1 g) (fun t ht => hH.2.2 t ht g) s hs
  have hnum : ((P.num s).val f).val g = P.den s * ((P.value s).val f).val g :=
    (congrArg (fun A : _ => (A.val f).val g) (smul_inv_smul₀ hPs (P.num s))).symm
  have hscaled : α * H s g = (n : ℂ) * ((P.value s).val f).val g := by
    apply mul_left_cancel₀ hPs
    rw [hc, hnum]
    ring
  change H s g = ((n : ℂ) / α) * ((P.value s).val f).val g
  calc
    H s g = (α * H s g) / α := (mul_div_cancel_left₀ _ hα).symm
    _ = _ := by rw [hscaled, mul_div_right_comm]

/-- At a parameter regular for both opposite presentations, the first
continuation is a compact-finite vector of the permuted module. The reverse
continuation with that vector as input has value `n²` times the original input. -/
def KPComplexAdjacentFlatInverseStatement : Prop :=
  ∀ (n m : ℕ), 0 < n →
  ∀ {i j : Fin (m + 1)}, j.val = i.val + 1 →
  ∀ (π : Blocks ℂ (singletons (m + 1))), (∀ u, (π u).IsIrreducibleAdmissible) →
  ∀ (d : Fin (m + 1) → ComplexCharacterData),
    IsBlockParameters complexParameterSystem π (fun u => [d u]) →
    let w := Equiv.swap i j
    let π' := permutedBlocks (B := singletons (m + 1)) w π
    let d' := fun u => d (w⁻¹ u)
    ∀ (P : SingletonSwapPresentation i j π) (Q : SingletonSwapPresentation i j π'),
      IsNormalizedPresentation complexParameterSystem 1 w π P →
      IsNormalizedPresentation complexParameterSystem 1 w π' Q →
    ∀ (f₀ : inducedKFinite π 0) (H : (Fin (m + 1) → ℂ) → GeneralLinear (m + 1) ℂ → ℂ),
      IsKPComplexAdjacentFlatValue n i j d f₀ H →
    ∀ s ∈ kpComplexAdjacentStrip n i j d,
    let s' := permutedParameter (B := singletons (m + 1)) w s
    s' ∈ kpComplexAdjacentStrip n i j d' →
    P.IsRegularAt s → Q.IsRegularAt s' →
    ∃ v : inducedKFinite π' s', v.val = H s ∧
      ∀ H' : (Fin (m + 1) → ℂ) → GeneralLinear (m + 1) ℂ → ℂ,
        IsKPComplexAdjacentFlatValue n i j d'
          (changeExponents (singletons (m + 1)) π' s' 0 v) H' →
        H' s' = (n : ℂ) ^ 2 • (changeExponents (singletons (m + 1)) π 0 s f₀).val

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem kpComplexAdjacentFlatInverse : KPComplexAdjacentFlatInverseStatement := by
  intro n m hn i j hij π hπ d hd w π' d' P Q hP hQ f₀ H hH s hs s' hs' hPs hQs
  let f := changeExponents (singletons (m + 1)) π 0 s f₀
  let α := kpComplexAdjacentScale (d i) (d j)
  let β := kpComplexAdjacentScale (d' i) (d' j)
  have hαβ : α * β = 1 := by
    simpa only [α, β, d', w, Equiv.Perm.coe_inv, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right] using kpComplexAdjacentScale_opposite (d i) (d j)
  let v : inducedKFinite π' s' := ((n : ℂ) / α) • (P.value s).val f
  refine ⟨v, (hH.eq_value hn hij hπ hd P hP hs hPs).symm, ?_⟩
  intro H' hH'
  have hπ' : ∀ u, (π' u).IsIrreducibleAdmissible := fun u => hπ (w⁻¹ u)
  have hd' : IsBlockParameters complexParameterSystem π' (fun u => [d' u]) :=
    fun u => hd (w⁻¹ u)
  have hvalue := hH'.eq_value hn hij hπ' hd' Q hQ hs' hQs
  rw [changeExponents_trans_apply, changeExponents_self_apply] at hvalue
  have hIdentity (u : Equiv.Perm (Fin (m + 1))) (hu : u = 1) :
      ∃ R : MeromorphicFamily π (permutedBlocks u π) id (permutedParameter u),
        IsNormalizedPresentation complexParameterSystem 1 u π R ∧ R.IsRegularAt s ∧
        ((R.value s).val f).val = f.val := by
    subst u
    obtain ⟨R, hR, hRs⟩ := normalizedHolomorphicAt_one complexParameterSystem 1 π s hd
    refine ⟨R, hR, hRs, ?_⟩
    rw [normalizedValue_one complexParameterSystem 1 ⟨R, hR, hRs, rfl⟩]
    rfl
  obtain ⟨R, hR, hRs, hRid⟩ := hIdentity (w * w) (Equiv.swap_mul_self i j)
  have hc := complexSingletonNormalizedCocycle 1 (m + 1) π hπ w w P Q R hP hQ hR
  have hvcomp : (Q.value s').val.comp (P.value s).val = (R.value s).val := by
    change ((Q.den s')⁻¹ • (Q.num s').val).comp ((P.den s)⁻¹ • (P.num s).val) =
      (R.den s)⁻¹ • (R.num s).val
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    exact smul_eq_of_cocycle hRs hPs hQs (hc s)
  have happly : ((Q.value s').val ((P.value s).val f)).val = f.val := by
    exact (congrArg (fun A : _ => (A f).val) hvcomp).trans hRid
  have hscalar : ((n : ℂ) / β) * ((n : ℂ) / α) = (n : ℂ) ^ 2 := by
    rw [div_mul_div_comm, mul_comm β α, hαβ, div_one, pow_two]
  funext g
  have hpoint := congrFun hvalue g
  change H' s' g = ((n : ℂ) / β) * ((Q.value s').val v).val g at hpoint
  rw [hpoint]
  dsimp only [v]
  rw [map_smul]
  change ((n : ℂ) / β) * (((n : ℂ) / α) *
    ((Q.value s').val ((P.value s).val f)).val g) = (n : ℂ) ^ 2 * f.val g
  rw [← mul_assoc, hscalar, happly]

end Langlands.KazhdanPatterson
