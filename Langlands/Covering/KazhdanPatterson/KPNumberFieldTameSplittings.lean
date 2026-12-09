import Langlands.Covering.KazhdanPatterson.RankOnePushoutIntegralSplitting
import Langlands.Covering.KazhdanPatterson.KPLocalIntegralSplittingProof
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceLocalCover

/-! # Splittings of the Steinberg pushouts over the integral points in tame degree -/

noncomputable section

namespace Langlands.KazhdanPatterson

open IsDedekindDomain NumberField KTheory ValuativeRel
open Covering.BrylinskiDeligne ClassFieldTheory.Local GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

section Swap

variable {F A : Type u} [Field F] [CommGroup A]

/-- The Steinberg symbol with its two arguments exchanged. -/
def swapSteinbergSymbol (B : SteinbergSymbol F A) : SteinbergSymbol F A where
  toFun a b := B b a
  map_mul_left' a₁ a₂ b := B.map_mul_right b a₁ a₂
  map_mul_right' a b₁ b₂ := B.map_mul_left b₁ b₂ a
  steinberg' a b h := B.steinberg b a (by rw [add_comm]; exact h)

@[simp] theorem swapSteinbergSymbol_apply (B : SteinbergSymbol F A) (a b : Fˣ) :
    swapSteinbergSymbol B a b = B b a :=
  rfl

end Swap

section LocalField

variable {F A : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup A]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A unit of the valuation ring has valuation one. -/
theorem valuation_eq_one_of_mem_integer_units {a : Fˣ}
    (ha : a ∈ (valuation F).integer.toSubmonoid.units) : valuation F (a : F) = 1 := by
  have h1 : valuation F (a : F) ≤ 1 := ha.1
  have h2 : valuation F ((a⁻¹ : Fˣ) : F) ≤ 1 := ha.2
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h2
  have hp : 0 < valuation F (a : F) := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr a.ne_zero)
  exact le_antisymm h1 ((inv_le_one₀ hp).mp h2)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A unit of valuation one is a unit of the valuation ring. -/
theorem mem_integer_units_of_valuation_eq_one {a : Fˣ} (ha : valuation F (a : F) = 1) :
    a ∈ (valuation F).integer.toSubmonoid.units := by
  refine ⟨le_of_eq ha, ?_⟩
  change valuation F ((a⁻¹ : Fˣ) : F) ≤ 1
  rw [Units.val_inv_eq_inv_val, map_inv₀, ha, inv_one]

/-- If `n` is invertible in the residue field, a unit `a` with `v(a - 1) < 1` is an `n`-th
power. -/
theorem mem_powers_of_valuation_sub_one_lt {n : ℕ} (htame : (n : 𝓀[F]) ≠ 0) {a : Fˣ}
    (ha : valuation F ((a : F) - 1) < 1) : a ∈ (powMonoidHom (α := Fˣ) n).range := by
  have hav : valuation F (a : F) = 1 := by
    rw [← map_one (valuation F)]
    exact (valuation F).map_eq_of_sub_lt (by simpa using ha)
  refine mem_powers_of_principalLevel_one htame (mem_integer_units_of_valuation_eq_one hav) ?_
  have h1 : (a : F) - 1 ∈ (valuation F).integer := ha.le
  refine mem_principalLevelIdeal.mpr ⟨⟨_, h1⟩, ?_, rfl⟩
  rw [pow_one]
  refine (IsLocalRing.mem_maximalIdeal _).mpr fun hunit => ?_
  exact (ne_of_lt ha) ((Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mp
    hunit)

/-- **Splitting over the integral points in tame degree.** Let `F` be a nonarchimedean local
field, `n` invertible in its residue field, `A` of exponent `n`, and `ρ` a homomorphism on the
kernel of the Steinberg projection of `SL_{r+1}(F)` sending every torus defect to a Steinberg
symbol `B` that is trivial on pairs of units. Then the pushout extension
`steinbergPushoutCocycle hc ρ` splits over the integral points `SL_{r+1}(𝒪)`. -/
theorem exists_integralSplitting_steinbergPushout {n : ℕ} (hn : (n : F) ≠ 0)
    (htame : (n : 𝓀[F]) ≠ 0) (hA : ∀ a : A, a ^ n = 1) {r : ℕ}
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ρ : (typeASteinbergProjection r F).ker →* A) (B : SteinbergSymbol F A)
    (hρ : ∀ (α : TypeARoot (r + 1)) (a b : Fˣ), ρ (typeASteinbergDefect α a b) = B a b)
    (hB : ∀ a b : Fˣ, valuation F (a : F) = 1 → valuation F (b : F) = 1 → B a b = 1)
    {O : Subring F} (hO : ∀ y, y ∈ O ↔ valuation F y ≤ 1) :
    ∃ s : integralSpecialLinear (r + 1) O →* (steinbergPushoutCocycle hc ρ).Extension,
      ∀ x, (s x).right = x.val := by
  have hpow : ∀ a b : Fˣ, valuation F ((a : F) - 1) < 1 → B a b = 1 := by
    intro a b ha
    obtain ⟨u, rfl⟩ := mem_powers_of_valuation_sub_one_lt htame ha
    rw [← SteinbergSymbol.toPairing_apply, powMonoidHom_apply, map_pow, MonoidHom.pow_apply, hA]
  have hOeq : O = (valuation F).integer := Subring.ext hO
  have hle : integralSpecialLinear (r + 1) O ≤
      integralSpecialLinear (r + 1) ((valuation F).integer : Subring F) := by
    rw [hOeq]
  obtain _ | _ | r := r
  · refine ⟨1, fun x => ?_⟩
    have hx : x.val = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      have h := x.val.2
      rw [Matrix.det_fin_one] at h
      simpa using h
    rw [hx]
    rfl
  · refine ⟨rankOnePushoutIntegralSplitting (swapSteinbergSymbol B) (valuation F) hc ρ
      (fun a b => ?_) hO (fun a b ha hb => ?_) (fun a b ha => ?_), fun x => rfl⟩
    · rw [hρ, swapSteinbergSymbol_apply]
      exact SteinbergSymbol.swap B b a
    · exact hB b a hb ha
    · rw [swapSteinbergSymbol_apply, SteinbergSymbol.swap, hpow a b ha, inv_one]
  · let σP := steinbergPushoutCocycle hc ρ
    have hq : Function.Surjective (projection σP) := projection_surjective σP
    have hc' := σP.ker_projection_le_center
    have hk' := σP.ker_projection_pow n hA
    have hρ' : ∀ (α : TypeARoot (r + 2 + 1)) (a b : Fˣ),
        ρ (typeASteinbergDefect α a b) = B.toPairing a b := fun α a b =>
      (hρ α a b).trans (SteinbergSymbol.toPairing_apply B a b).symm
    have hT : HasTrivialCorootDefectsOn n hq hn hc' hk' (tameIwahoriLevel F).V := by
      intro i j hij a ha b hb
      exact steinbergPushout_rootCorootPowerDefect_eq_one_of_symbol hc ρ n hn hA B.toPairing hρ'
        hij ((SteinbergSymbol.toPairing_apply B a b).trans
          (hB a b (valuation_eq_one_of_mem_integer_units ha)
            (valuation_eq_one_of_mem_integer_units hb)))
    have hD : ∀ (k : Fin (r + 2)), ∀ u ∈ (tameIwahoriLevel F).V,
        (u : F) - 1 ∈ (tameIwahoriLevel F).𝔞 → ∀ b : Fˣ,
        rootCorootPowerDefect n hq hn hc' hk' (Fin.castSucc_lt_succ (i := k)).ne u b = 1 :=
      fun _ u hu hu1 b =>
        steinbergPushout_rootCorootPowerDefect_eq_one hc ρ n hn hA B.toPairing hρ' _
          (mem_powers_of_principalLevel_one htame hu hu1) b
    have hr : 2 ≤ r + 2 := by omega
    exact ⟨(tameIntegralSection n hq hn hc' hk' hT hD hr).comp (Subgroup.inclusion hle),
      fun x => tameIntegralSection_projects n hq hn hc' hk' hT hD hr _⟩

end LocalField

namespace WeilHilbertSymbol

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

/-- At a finite place, `kpNumberFieldIntegralRings` is the valuation ring of the valuation
relation of the completion. -/
theorem mem_kpNumberFieldIntegralRings_iff (w : HeightOneSpectrum (𝓞 K))
    (y : (HeightOneSpectrum.adicAbv K w).Completion) :
    y ∈ (kpNumberFieldIntegralRings (.inl w) : Subring (HeightOneSpectrum.adicAbv K w).Completion) ↔
      valuation (HeightOneSpectrum.adicAbv K w).Completion y ≤ 1 := by
  let d := discreteLocalValuation (HeightOneSpectrum.adicAbv K w).Completion
  change d y ≤ 1 ↔ _
  rw [← map_one d, ← Valuation.vle_iff_le,
    Valuation.vle_iff_le (valuation (HeightOneSpectrum.adicAbv K w).Completion), map_one]

/-- A unit of valuation one of the completion at a finite place is a local unit. -/
theorem mem_finitePlaceUnits_of_valuation_eq_one (w : HeightOneSpectrum (𝓞 K))
    {a : (HeightOneSpectrum.adicAbv K w).Completionˣ}
    (ha : valuation (HeightOneSpectrum.adicAbv K w).Completion
      (a : (HeightOneSpectrum.adicAbv K w).Completion) = 1) : a ∈ finitePlaceUnits w := by
  let d := discreteLocalValuation (HeightOneSpectrum.adicAbv K w).Completion
  rw [finitePlaceUnits, Valuation.mem_unitGroup_iff, ← map_one d, le_antisymm_iff,
    ← Valuation.vle_iff_le, ← Valuation.vle_iff_le,
    Valuation.vle_iff_le (valuation (HeightOneSpectrum.adicAbv K w).Completion),
    Valuation.vle_iff_le (valuation (HeightOneSpectrum.adicAbv K w).Completion), map_one, ha]
  exact ⟨le_rfl, le_rfl⟩

/-- **Splitting at the tame finite places.** At a finite place `w` where `n` has absolute value
one, if `ρ` sends every torus defect to the inverse of the place pairing
`kpNumberFieldPlacePairing`, the pushout extension `steinbergPushoutCocycle hc ρ` splits over the
integral points `SL_{r+1}(𝒪_w)`. -/
theorem exists_kpFinitePlaceTameSplitting (w : HeightOneSpectrum (𝓞 K))
    (hw : HeightOneSpectrum.adicAbv K w (n : K) = 1) {r : ℕ}
    (hc : (typeASteinbergProjection r (placeCompletion K (.inl w))).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K (.inl w))))
    (ρ : (typeASteinbergProjection r (placeCompletion K (.inl w))).ker →* rootsOfUnity n K)
    (hcoeff : ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K (.inl w))ˣ),
      ρ (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ (.inl w) a b)⁻¹) :
    ∃ s : integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings (.inl w)) →*
        (steinbergPushoutCocycle hc ρ).Extension, ∀ x, (s x).right = x.val :=
  exists_integralSplitting_steinbergPushout (F := (HeightOneSpectrum.adicAbv K w).Completion)
    (kpFinitePlace_natCast_ne_zero w) (natCast_residue_finitePlaceCompletion_ne_zero w hw)
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hc ρ
    (finitePlaceSteinbergSymbol w hζ)
    (fun α a b => (hcoeff α a b).trans
      ((congrArg (·⁻¹) (kpNumberFieldPlacePairing_apply hζ (.inl w) a b)).trans
        ((congrArg (·⁻¹) (SteinbergSymbol.swap (finitePlaceSteinbergSymbol w hζ) a b)).trans
          (inv_inv _))))
    (fun _ _ ha hb => finitePlaceSteinbergSymbol_units w hζ hw
      (mem_finitePlaceUnits_of_valuation_eq_one w ha)
      (mem_finitePlaceUnits_of_valuation_eq_one w hb))
    (mem_kpNumberFieldIntegralRings_iff w)

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
