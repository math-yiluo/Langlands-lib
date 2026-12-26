import Langlands.Stabilization.Local.Weighted.UnitCorrectionStatement
import Langlands.Stabilization.Local.Weighted.RationalCharacterProof

/-! # Equality of scaled and ordinary correction families for unit root values -/

open Classical Finset Filter Topology Langlands.GMFamily Langlands.LocalField
open Langlands.CharZeroLocalField Langlands.Endoscopy.Weighted.LogGerm

universe u v

namespace Langlands.Stabilization.Local.Weighted
namespace UnitComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

private lemma small_unit (hp : 6 < residueChar F) {n : ℕ} (hn : 0 < n) (hl : n ≤ 6) :
    residueNormalizedAbsoluteValue F (n : F) = 1 := by
  let x : Fˣ := Units.mk0 (n : F) (Nat.cast_ne_zero.mpr hn.ne')
  apply residueNormalizedAbsoluteValue_unit F x
  rw [Valuation.mem_unitGroup_iff]
  exact valuation_natCast_eq_one F fun h => (Nat.le_of_dvd hn h).not_gt (hl.trans_lt hp)

variable (R : Finset E) (B : E → ℚ) (a : Submodule ℝ E)

private lemma scale (α : E) : restrictedRoot a (scaledRoot B α) =
    (((B α)⁻¹ : ℚ) : ℝ) • (restrictedRoot a α) := by
  rw [scaledRoot, restrictedRoot, map_smul, ← Rat.cast_inv]
  rfl

private lemma to_ordinary
    (hu : ∀ α ∈ R, 0 < B α ∧ residueNormalizedAbsoluteValue F (B α : F) = 1)
    {x : a} (hx : x ∈ restrictedB R B a) :
    ∃ β ∈ (restrictedRoots a R).erase 0, ∃ s : ℚ, 0 < s ∧
      residueNormalizedAbsoluteValue F (s : F) = 1 ∧ x = (s : ℝ) • β := by
  obtain ⟨hne, hx'⟩ := mem_erase.mp hx
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx'
  obtain ⟨α, hα, rfl⟩ := mem_image.mp hz
  obtain ⟨hpos, hunit⟩ := hu α hα
  have he : restrictedRoot a (scaledRoot B α) = (((B α)⁻¹ : ℚ) : ℝ) • restrictedRoot a α := by
    exact scale B a α
  refine ⟨restrictedRoot a α, mem_erase.mpr ⟨?_, mem_image_of_mem _ hα⟩,
    (B α)⁻¹, inv_pos.mpr hpos, ?_, he⟩
  · intro hz
    exact hne (by rw [he, hz, smul_zero])
  · rw [Rat.cast_inv, map_inv₀, hunit, inv_one]

private lemma to_scaled (hu : ∀ α ∈ R, 0 < B α) {x : a}
    (hx : x ∈ (restrictedRoots a R).erase 0) :
    ∃ y ∈ restrictedB R B a, ∃ s : ℚ, 0 < s ∧ y = (s : ℝ) • x := by
  obtain ⟨hne, hx'⟩ := mem_erase.mp hx
  obtain ⟨α, hα, rfl⟩ := mem_image.mp hx'
  have hp := inv_pos.mpr (hu α hα)
  refine ⟨restrictedRoot a (scaledRoot B α), mem_erase.mpr
    ⟨?_, mem_image_of_mem _ (mem_image_of_mem (scaledRoot B) hα)⟩, (B α)⁻¹, hp, ?_⟩
  · rw [scale]
    exact smul_ne_zero (by positivity) hne
  · exact scale B a α

omit [FiniteDimensional ℝ E] in
private lemma ratio [DecidableEq E] (T U : Finset E) (hp : 6 < residueChar F) (hz : 0 ∉ U)
    (hs : ∀ x ∈ T, ∃ β ∈ U, ∃ s : ℚ, 0 < s ∧
      residueNormalizedAbsoluteValue F (s : F) = 1 ∧ x = (s : ℝ) • β)
    (hi : ∀ β ∈ U, ∃ δ ∈ U, ∀ γ ∈ rationalRay U β, ∃ n : ℕ, 0 < n ∧ n ≤ 6 ∧ γ = n • δ)
    (x : E) (hx : x ∈ T ∪ U) (q : ℚ) (hq : 0 < q) (hy : (q : ℝ) • x ∈ T ∪ U) :
    residueNormalizedAbsoluteValue F (q : F) = 1 := by
  have lift (z : E) (h : z ∈ T ∪ U) : ∃ β ∈ U, ∃ s : ℚ, 0 < s ∧
      residueNormalizedAbsoluteValue F (s : F) = 1 ∧ z = (s : ℝ) • β := by
    rcases mem_union.mp h with ht | hu
    · exact hs z ht
    · exact ⟨z, hu, 1, one_pos, by simp, by simp⟩
  obtain ⟨β, hb, s, hs', hsu, he⟩ := lift x hx
  obtain ⟨γ, hg, t, ht, htu, he'⟩ := lift _ hy
  obtain ⟨δ, hd, H⟩ := hi β hb
  have hδ : δ ≠ 0 := by rintro rfl; contradiction
  have hr : γ ∈ rationalRay U β := by
    refine mem_filter.mpr ⟨hg, q * s / t, div_pos (mul_pos hq hs') ht, ?_⟩
    have ht' : (t : ℝ) ≠ 0 := by positivity
    rw [Rat.cast_div, Rat.cast_mul, div_eq_inv_mul, mul_smul, mul_smul, ← he, he',
      inv_smul_smul₀ ht']
  obtain ⟨n, hn, hn', hβ⟩ := H β (mem_filter.mpr ⟨hb, 1, one_pos, by simp⟩)
  obtain ⟨m, hm, hm', hγ⟩ := H γ hr
  have hrat : q * s * (n : ℚ) = t * (m : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    apply smul_left_injective ℝ hδ
    dsimp only
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
      mul_smul, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      ← hβ, ← hγ, ← he, he']
  have h := congrArg (fun z : ℚ => residueNormalizedAbsoluteValue F (z : F)) hrat
  simpa only [Rat.cast_mul, Rat.cast_natCast, map_mul, small_unit F hp hn hn',
    small_unit F hp hm hm', hsu, htu, mul_one] using h

private def Pos (S : Finset E) (α : a) : Prop :=
  α ≠ 0 ∧ ∃ δ ∈ restrictedRoots a S, ∃ q : ℚ, 0 < q ∧ α = (q : ℝ) • δ

private lemma pos_scale (S : Finset E) (α : a) (q : ℚ) (hq : 0 < q) :
    Pos a S ((q : ℝ) • α) ↔ Pos a S α := by
  have hn : (q : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨ha, δ, hd, p, hp, he⟩
    refine ⟨fun hz => ha (by rw [hz, smul_zero]), δ, hd, q⁻¹ * p, mul_pos (inv_pos.mpr hq) hp, ?_⟩
    rw [Rat.cast_mul, Rat.cast_inv, mul_smul, ← he, inv_smul_smul₀ hn]
  · rintro ⟨ha, δ, hd, p, hp, he⟩
    exact ⟨smul_ne_zero hn ha, δ, hd, q * p, mul_pos hq hp, by rw [he, Rat.cast_mul, mul_smul]⟩

omit [FiniteDimensional ℝ E] in
private lemma ray_iff {W : Finset E} {x y : E} (hy : y ∈ W) :
    rationalRay W y = rationalRay W x ↔ ∃ q : ℚ, 0 < q ∧ y = (q : ℝ) • x := by
  constructor
  · intro h
    have he : y ∈ rationalRay W y := mem_filter.mpr ⟨hy, 1, one_pos, by simp⟩
    rw [h] at he
    exact (mem_filter.mp he).2
  · rintro ⟨q, hq, rfl⟩
    ext z
    simp only [rationalRay, mem_filter]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p * q, mul_pos hp hq, by rw [Rat.cast_mul, mul_smul]⟩
    · rintro ⟨p, hp, rfl⟩
      have hn : (q : ℝ) ≠ 0 := by positivity
      exact ⟨p / q, div_pos hp hq, by rw [Rat.cast_div, ← mul_smul, div_mul_cancel₀ _ hn]⟩

private noncomputable def factor (S : Finset E) (d : a → ℝ) (x : E) : ℂ :=
  if Pos a S (restrictedRoot a x) then Complex.I * Real.log (d (restrictedRoot a x)) else 0

private lemma product (T : Finset E) (ρ : E → E) (S : Finset E) (d : a → ℝ)
    (Λ : StrongDual ℝ a) :
    centralizerProduct a T ρ d S Λ = Complex.exp
      (∑ x ∈ T, (((2 : ℝ)⁻¹ • Λ) (restrictedRoot a (ρ x)) : ℂ) * factor a S d x) := by
  let P := centralizerPositive a T S
  let M := (2 : ℝ)⁻¹ • Λ
  have hp : ∀ x ∈ P, restrictedRoot a x ∈ restrictedRoots a P :=
    fun _ hx => mem_image_of_mem _ hx
  have hf : (∑ x ∈ T, (M (restrictedRoot a (ρ x)) : ℂ) * factor a S d x) =
      ∑ x ∈ P, (M (restrictedRoot a (ρ x)) : ℂ) *
        (Complex.I * Real.log (d (restrictedRoot a x))) := by
    have he : P = T.filter (fun x => Pos a S (restrictedRoot a x)) := by
      ext x
      unfold P centralizerPositive
      rw [mem_filter, mem_filter]
      rfl
    rw [he, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold factor
    split <;> simp
  rw [hf, ← sum_fiberwise_of_maps_to hp, Complex.exp_sum]
  refine prod_congr rfl ?_
  intro α hα
  have ha : Pos a S α := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hα
    exact (mem_filter.mp hx).2
  have he : (T.filter fun x => restrictedRoot a x = α) =
      (P.filter fun x => restrictedRoot a x = α) := by
    ext x
    simp only [P, centralizerPositive, mem_filter]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨⟨hx, ha⟩, rfl⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  unfold rootCorrection projectedRho
  rw [he, map_sum, Complex.ofReal_sum, Finset.sum_mul]
  apply congrArg Complex.exp
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]

private lemma compare [DecidableEq E] (T U : Finset E) (ρ τ : E → E) (d : a → ℝ)
    (he : ∀ x ∈ T ∪ U, ∀ y ∈ T ∪ U, (∃ q : ℚ, 0 < q ∧ y = (q : ℝ) • x) →
      d (restrictedRoot a y) = d (restrictedRoot a x))
    (hs : ∀ β ∈ T ∪ U, ∑ γ ∈ rationalRay T β, ρ γ = ∑ γ ∈ rationalRay U β, τ γ) :
    centralizerProduct a T ρ d = centralizerProduct a U τ d := by
  funext S Λ
  rw [product, product]
  apply congrArg Complex.exp
  let W := T ∪ U
  let M := (2 : ℝ)⁻¹ • Λ
  have hm : ∀ V ⊆ W, ∀ x ∈ V, rationalRay W x ∈ W.image (rationalRay W) :=
    fun _ h _ hx => mem_image_of_mem _ (h hx)
  rw [← sum_fiberwise_of_maps_to (hm T subset_union_left),
    ← sum_fiberwise_of_maps_to (hm U subset_union_right)]
  refine sum_congr rfl ?_
  intro C hC
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
  have hv (V : Finset E) (hV : V ⊆ W) (f : E → E) :
      (∑ y ∈ V with rationalRay W y = rationalRay W x,
        (M (restrictedRoot a (f y)) : ℂ) * factor a S d y) =
      (M (restrictedRoot a (∑ y ∈ rationalRay V x, f y)) : ℂ) * factor a S d x := by
    have hv' : (V.filter fun y => rationalRay W y = rationalRay W x) = rationalRay V x := by
      ext y
      rw [mem_filter]
      unfold rationalRay
      rw [mem_filter]
      exact and_congr_right fun hy => ray_iff (x := x) (hV hy)
    rw [hv']
    unfold restrictedRoot
    rw [map_sum, map_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine sum_congr rfl fun y hy => ?_
    have h := he x hx y (hV (mem_filter.mp hy).1) (mem_filter.mp hy).2
    obtain ⟨_, q, hq, hxy⟩ := mem_filter.mp hy
    have hp : Pos a S (restrictedRoot a y) ↔ Pos a S (restrictedRoot a x) := by
      rw [hxy, restrictedRoot, map_smul]
      exact pos_scale a S (restrictedRoot a x) q hq
    simp only [factor, h, hp]
  rw [hv T subset_union_left, hv U subset_union_right, hs x hx]

variable {I : Type} [Fintype I]

private lemma bases (W : Finset E) (χ : a → I → ℚ)
    (hq : ∀ x ∈ W, ∀ q : ℚ, 0 < q → (q : ℝ) • x ∈ W → residueNormalizedAbsoluteValue F (q : F) = 1)
    (hc : ∀ α ∈ (restrictedRoots a W).erase 0, ∀ q : ℚ, 0 < q →
      (q : ℝ) • α ∈ (restrictedRoots a W).erase 0 → χ ((q : ℝ) • α) = q • χ α) :
    ∀ᶠ t in 𝓝 (1 : Torus F I), ∀ x ∈ W, ∀ y ∈ W,
      (∃ q : ℚ, 0 < q ∧ y = (q : ℝ) • x) →
      rationalBase F (χ (restrictedRoot a y)) t = rationalBase F (χ (restrictedRoot a x)) t := by
  refine (Finset.eventually_all W).mpr fun x hx => (Finset.eventually_all W).mpr fun y hy => ?_
  by_cases h : ∃ q : ℚ, 0 < q ∧ y = (q : ℝ) • x
  · obtain ⟨q, hp, rfl⟩ := h
    have he : restrictedRoot a ((q : ℝ) • x) = (q : ℝ) • restrictedRoot a x := by
      rw [restrictedRoot, map_smul]
      rfl
    by_cases hz : restrictedRoot a x = 0
    · exact Eventually.of_forall fun _ _ => by rw [he, hz, smul_zero]
    have ha : restrictedRoot a x ∈ (restrictedRoots a W).erase 0 :=
      mem_erase.mpr ⟨hz, mem_image_of_mem _ hx⟩
    have hb : (q : ℝ) • restrictedRoot a x ∈ (restrictedRoots a W).erase 0 :=
      mem_erase.mpr ⟨smul_ne_zero (by positivity) hz, he ▸ mem_image_of_mem (restrictedRoot a) hy⟩
    filter_upwards [(rationalCharacterLaws F).2.2.2.2 (χ (restrictedRoot a x)) q] with t ht
    intro _
    rw [he, hc _ ha q hp hb, ht, hq x hx q hp hy, one_mul]
  · exact Eventually.of_forall fun _ hh => (h hh).elim

private lemma off_walls (T U : Finset E) (χ : a → I → ℚ) (t : Torus F I)
    (hs : ∀ x ∈ T, ∃ y ∈ U, ∃ q : ℚ, 0 < q ∧ y = (q : ℝ) • x)
    (he : ∀ x ∈ T, ∀ y ∈ U, (∃ q : ℚ, 0 < q ∧ y = (q : ℝ) • x) →
      rationalBase F (χ (restrictedRoot a y)) t = rationalBase F (χ (restrictedRoot a x)) t)
    (h : t ∈ offRationalWalls a F U χ) : t ∈ offRationalWalls a F T χ := by
  intro α hα
  obtain ⟨hn, hm⟩ := mem_erase.mp hα
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
  obtain ⟨y, hy, q, hq, hxy⟩ := hs x hx
  have hn' : restrictedRoot a y ≠ 0 := by
    rw [hxy, restrictedRoot, map_smul]
    exact smul_ne_zero (by positivity) hn
  rw [← he x hx y hy ⟨q, hq, hxy⟩]
  exact h _ (mem_erase.mpr ⟨hn', mem_image_of_mem _ hy⟩)

end UnitComparison

open UnitComparison

/-- The unit comparison of MW II.1.9(7)–(9) for correction families and their
limits: unit ratios on rays, equality of the families near one, agreement of the
general-position filters and equality of the corrected limits. -/
theorem unitCorrection : UnitCorrection.{u, v} := by
  intro F _ _ _ _ _ I _ E _ _ _ R B a b ρ τ χ A T U X D D₀ r r₀ hp hu hi hc hs
  have hto := fun x (hx : x ∈ T) => to_ordinary F R B a hu hx
  have hq := ratio F T U hp (notMem_erase _ _) hto hi
  have hb := bases F b (T ∪ U) χ hq (by
    convert hc using 1
    unfold X
    congr!)
  have hr : ∀ᶠ t in 𝓝 (1 : Torus F I), r t = r₀ t := by
    filter_upwards [hb] with t ht
    exact UnitComparison.compare b T U ρ τ (fun α => rationalBase F (χ α) t) ht hs
  have hd : 𝓝[D] (1 : Torus F I) = 𝓝[D₀] (1 : Torus F I) := by
    apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
    filter_upwards [hb] with t ht
    apply propext
    constructor
    · exact off_walls F b U T χ t (fun _ hx => to_scaled R B a (fun α hα => (hu α hα).1) hx)
        (fun x hx y hy => ht x (mem_union_right _ hx) y (mem_union_left _ hy))
    · refine off_walls F b T U χ t ?_
        (fun x hx y hy => ht x (mem_union_left _ hx) y (mem_union_right _ hy))
      intro x hx
      obtain ⟨β, hβ, s, hpos, _, he⟩ := hto x hx
      refine ⟨β, hβ, s⁻¹, inv_pos.mpr hpos, ?_⟩
      rw [he, Rat.cast_inv, inv_smul_smul₀ (by positivity : (s : ℝ) ≠ 0)]
  refine ⟨hq, hr, hd, ?_⟩
  intro L J
  have hsum : correctedSum L b r J =ᶠ[𝓝[D₀] 1] correctedSum L b r₀ J := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds] with t ht
    unfold correctedSum
    rw [ht]
  unfold correctedLimit limUnder
  rw [hd, Filter.map_congr hsum]

end Langlands.Stabilization.Local.Weighted
