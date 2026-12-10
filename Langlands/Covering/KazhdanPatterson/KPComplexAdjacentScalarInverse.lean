import Langlands.Covering.KazhdanPatterson.KPComplexAdjacentFlatValues
import Langlands.Covering.KazhdanPatterson.KPComplexFlatFamily
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocyclePresentations

/-! # The simple inverse on compact-finite scalar complex flat families -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Set Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
  Langlands.NormalizedIntertwining Langlands.NormalizedIntertwining.Archimedean BlockShape

variable {r : ℕ}
local notation "V" => (Fin r → ℂ)
local notation "G" => GeneralLinear r ℂ
local notation "ΓD" => gammaComplex.denominator

/-- The simple Gamma-normalized continuation of a scalar flat family, expressed
in its exponents. -/
def IsKPComplexSimpleFlatValue (n : ℕ) (i j : Fin r) (k : Fin r → ℤ)
    (F H : V → G → ℂ) : Prop :=
  (∀ g, DifferentiableOn ℂ (fun s => H s g) {s | -1 < (n : ℝ) * (s i - s j).re}) ∧
  ∀ s, 0 < (s i - s j).re → ∀ g,
    let t := complexSimpleGammaArgument n (k j - k i) (s i - s j)
    ΓD (1 + t) * H s g = ΓD t * kpComplexIntertwiningIntegral (Equiv.swap i j) (F s) g

private theorem isKPComplexFlatFamily_characterBlocks (d : Fin r → ComplexCharacterData)
    (f₀ : inducedKFinite (kpComplexCharacterBlocks d) 0) :
    IsKPComplexFlatFamily (fun u => (d u).weight) (fun s =>
      (changeExponents (singletons r) (kpComplexCharacterBlocks d) 0
        (s - fun u => (d u).exponent) f₀).val) := by
  let e : V := fun u => (d u).exponent
  let π := kpComplexCharacterBlocks d
  let f (s : V) := changeExponents (singletons r) π 0 (s - e) f₀
  refine ⟨fun s => ?_, fun s t x hx => ?_⟩
  · have hm := (inducedKFinite_kpComplexCharacterBlocks d (s - e)).le (f s).property
    have hmem := (Submodule.mem_inf.mp hm).1
    change (f s).val ∈ principalSeries ℂ r
      (kpComplexCharacterFamily (fun u => (d u).weight) (s - e + e)) at hmem
    simpa only [sub_add_cancel] using hmem
  · let κ : unitaryCompact ℂ r := ⟨x, hx⟩
    change (f s).val κ.val = (f t).val κ.val
    rw [apply_eq_compactRestriction_one (f s) κ, apply_eq_compactRestriction_one (f t) κ]
    simp [f]

private theorem IsKPComplexSimpleFlatValue.to_characterBlocks {n m : ℕ} (hn : 0 < n)
    {i j : Fin (m + 1)} {d : Fin (m + 1) → ComplexCharacterData}
    {f₀ : inducedKFinite (kpComplexCharacterBlocks d) 0}
    {F H : (Fin (m + 1) → ℂ) → GeneralLinear (m + 1) ℂ → ℂ}
    (hF : IsKPComplexFlatFamily (fun u => (d u).weight) F)
    (h : IsKPComplexSimpleFlatValue n i j (fun u => (d u).weight) F H)
    (htransport : ∀ t, F (t + fun u => (d u).exponent) =
      (changeExponents (singletons (m + 1)) (kpComplexCharacterBlocks d) 0 t f₀).val) :
    IsKPComplexAdjacentFlatValue n i j d f₀ (fun t => H (t + fun u => (d u).exponent)) := by
  let e : Fin (m + 1) → ℂ := fun u => (d u).exponent
  let χ := (d i).mul (d j).inverse
  let z (t : Fin (m + 1) → ℂ) := t i - t j + χ.exponent
  have hgap (t : Fin (m + 1) → ℂ) : (t + e) i - (t + e) j = z t := by
    change t i + (d i).exponent - (t j + (d j).exponent) =
      t i - t j + ((d i).exponent + -(d j).exponent)
    ring
  have hweight : ((d j).weight - (d i).weight).natAbs = χ.weight.natAbs := by
    change ((d j).weight - (d i).weight).natAbs = ((d i).weight + -(d j).weight).natAbs
    rw [← neg_sub, Int.natAbs_neg, sub_eq_add_neg]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨fun t => htransport t ▸ hF.1 (t + e), fun g => ?_, fun t ht g => ?_⟩
  · refine (h.1 g).comp (differentiable_id.add_const e).differentiableOn ?_
    intro t ht
    change -1 < (n : ℝ) * ((t + e) i - (t + e) j).re
    rw [hgap, mul_comm]
    exact (div_lt_iff₀ hnR).mp ht
  · have hval := h.2 (t + e) (hgap t ▸ ht) g
    change (ΓD (1 + complexSimpleGammaArgument n ((d j).weight - (d i).weight)
      ((t + e) i - (t + e) j))) * H (t + e) g =
        ΓD (complexSimpleGammaArgument n ((d j).weight - (d i).weight)
          ((t + e) i - (t + e) j)) * kpComplexIntertwiningIntegral (Equiv.swap i j) (F (t + e)) g
      at hval
    rw [htransport t] at hval
    simpa only [complexSimpleGammaArgument, hgap, hweight] using hval

/-- On an open dense set of exponents, the first simple continuation of a
compact-finite flat family is a compact-finite value in the swapped principal
series. The opposite continuation on the flat family through this value
multiplies the original value by `n²`. -/
def KPComplexAdjacentScalarInverseStatement : Prop :=
  ∀ (n m : ℕ), 0 < n → ∀ {i j : Fin (m + 1)}, j.val = i.val + 1 →
  ∀ (d : Fin (m + 1) → ComplexCharacterData),
    let k := fun u => (d u).weight
    let w := Equiv.swap i j
    let k' := k ∘ w.symm
    ∃ U : Set (Fin (m + 1) → ℂ), IsOpen U ∧ Dense U ∧
      ∀ (F H : (Fin (m + 1) → ℂ) → GeneralLinear (m + 1) ℂ → ℂ),
      IsKPComplexFlatFamily k F →
      (∃ t, F t ∈ kFiniteFunctions (principalSeries ℂ (m + 1) (kpComplexCharacterFamily k t))
        (unitaryCompact ℂ (m + 1))) →
      IsKPComplexSimpleFlatValue n i j k F H →
      ∀ s ∈ U, -1 < (n : ℝ) * (s i - s j).re → (n : ℝ) * (s i - s j).re < 1 →
        H s ∈ kFiniteFunctions (principalSeries ℂ (m + 1) (kpComplexCharacterFamily k'
          (permutedParameter (B := singletons (m + 1)) w s))) (unitaryCompact ℂ (m + 1)) ∧
        ∀ H', IsKPComplexSimpleFlatValue n i j k' (kpComplexFlatExtension (H s)) H' →
          H' (permutedParameter (B := singletons (m + 1)) w s) = (n : ℂ) ^ 2 • F s

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem kpComplexAdjacentScalarInverse : KPComplexAdjacentScalarInverseStatement := by
  intro n m hn i j hij d k w k'
  let X := Fin (m + 1) → ℂ
  let B := singletons (m + 1)
  let e : X := fun u => (d u).exponent
  let π := kpComplexCharacterBlocks d
  let d' := fun u => d (w⁻¹ u)
  let π' := kpComplexCharacterBlocks d'
  let ρ : X → X := permutedParameter (B := B) w
  let T : X ≃ₜ X := Homeomorph.addRight (-e)
  have hT (s : X) : T s = s - e := by simp [T, sub_eq_add_neg]
  obtain ⟨P, hP⟩ := exists_complexNormalizedPresentation unnormalizedPresentationExistence.2 1
    (B := B) (π := π) (kpComplexCharacterBlocks_isIrreducibleAdmissible d) w
  obtain ⟨Q, hQ⟩ := exists_complexNormalizedPresentation unnormalizedPresentationExistence.2 1
    (B := B) (π := π') (kpComplexCharacterBlocks_isIrreducibleAdmissible d') w
  have hQρ : IsOpen (ρ ⁻¹' {s | Q.IsRegularAt s}) ∧ Dense (ρ ⁻¹' {s | Q.IsRegularAt s}) :=
    open_dense_preimage_permutedParameter w Q.open_dense_regular
  let U₀ : Set X := {s | P.IsRegularAt s} ∩ ρ ⁻¹' {s | Q.IsRegularAt s}
  have hU₀ : IsOpen U₀ ∧ Dense U₀ :=
    ⟨P.open_dense_regular.1.inter hQρ.1, P.open_dense_regular.2.inter_of_isOpen_left
      hQρ.2 P.open_dense_regular.1⟩
  refine ⟨T ⁻¹' U₀, hU₀.1.preimage T.continuous, hU₀.2.preimage T.isOpenMap, ?_⟩
  rintro F H hF ⟨t₀, ht₀⟩ h s hs hslo hshi
  let t := s - e
  let e' : X := fun u => (d' u).exponent
  have hs₀ : t ∈ U₀ := by
    change T s ∈ U₀ at hs
    rwa [hT] at hs
  have hFext : F = kpComplexFlatExtension (F t₀) :=
    hF.eq_of_apply_eq (isKPComplexFlatFamily_flatExtension ht₀) (kpComplexFlatExtension_apply_self ht₀).symm
  have hFe : F e ∈ inducedKFinite π 0 := by
    rw [inducedKFinite_kpComplexCharacterBlocks]
    change F e ∈ kFiniteFunctions (principalSeries ℂ (m + 1)
      (kpComplexCharacterFamily k (0 + e))) (unitaryCompact ℂ (m + 1))
    rw [zero_add, congrFun hFext e]
    exact kpComplexFlatExtension_mem ht₀ e
  let f₀ : inducedKFinite π 0 := ⟨F e, hFe⟩
  have heq : F = fun s => (changeExponents B π 0 (s - e) f₀).val := by
    refine hF.eq_of_apply_eq (isKPComplexFlatFamily_characterBlocks d f₀) (s₀ := e) ?_
    change F e = (changeExponents B π 0 (e - e) f₀).val
    rw [sub_self, changeExponents_self_apply]
  have htransport (u : X) : F (u + e) = (changeExponents B π 0 u f₀).val :=
    (congrFun heq (u + e)).trans (congrArg (fun v => (changeExponents B π 0 v f₀).val)
      (add_sub_cancel_right u e))
  have hH := h.to_characterBlocks hn hF htransport
  have htadd : t + e = s := sub_add_cancel s e
  have htadd' : ρ t + e' = ρ s := by
    funext u
    exact congrFun htadd (w⁻¹ u)
  have hρi (v : X) : ρ v i = v j := by simp [ρ, permutedParameter, w]
  have hρj (v : X) : ρ v j = v i := by simp [ρ, permutedParameter, w]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hstrip (D : Fin (m + 1) → ComplexCharacterData) (u : X)
      (heff : -1 < (n : ℝ) * ((u + fun a => (D a).exponent) i -
        (u + fun a => (D a).exponent) j).re) : u ∈ kpComplexAdjacentStrip n i j D := by
    have heq : (u + fun a => (D a).exponent) i - (u + fun a => (D a).exponent) j =
        u i - u j + ((D i).mul (D j).inverse).exponent := by
      change u i + (D i).exponent - (u j + (D j).exponent) =
        u i - u j + ((D i).exponent + -(D j).exponent)
      ring
    change -(1 : ℝ) / n < (u i - u j + ((D i).mul (D j).inverse).exponent).re
    rw [← heq]
    exact (div_lt_iff₀ hnR).mpr (by rwa [mul_comm])
  have htstrip := hstrip d t (by rwa [htadd])
  have htstrip' := hstrip d' (ρ t) (by
    rw [htadd', hρi, hρj, ← neg_sub (s i), Complex.neg_re, mul_neg]
    linarith)
  obtain ⟨v, hv, hinv⟩ := kpComplexAdjacentFlatInverse n m hn hij π
    (kpComplexCharacterBlocks_isIrreducibleAdmissible d) d (kpComplexCharacterBlocks_isBlockParameters d)
    P Q hP hQ f₀ (fun t => H (t + e)) hH t htstrip htstrip' hs₀.1 hs₀.2
  change v.val = H (t + e) at hv
  rw [htadd] at hv
  have hmem : H s ∈ kFiniteFunctions (principalSeries ℂ (m + 1)
      (kpComplexCharacterFamily k' (ρ s))) (unitaryCompact ℂ (m + 1)) := by
    have hm := (inducedKFinite_kpComplexCharacterBlocks d' (ρ t)).le v.property
    change v.val ∈ kFiniteFunctions (principalSeries ℂ (m + 1)
      (kpComplexCharacterFamily k' (ρ t + e'))) (unitaryCompact ℂ (m + 1)) at hm
    rwa [htadd', hv] at hm
  refine ⟨hmem, fun H' hH' => ?_⟩
  let f₀' := changeExponents B π' (ρ t) 0 v
  have hf' := isKPComplexFlatFamily_flatExtension hmem
  have heq' : kpComplexFlatExtension (H s) =
      fun u => (changeExponents B π' 0 (u - e') f₀').val := by
    refine hf'.eq_of_apply_eq (isKPComplexFlatFamily_characterBlocks d' f₀') (s₀ := ρ s) ?_
    have he : ρ s - e' = ρ t := (eq_sub_of_add_eq htadd').symm
    rw [kpComplexFlatExtension_apply_self hmem, he]
    dsimp only [f₀']
    rw [changeExponents_trans_apply, changeExponents_self_apply, hv]
  have htransport' (u : X) : kpComplexFlatExtension (H s) (u + e') =
      (changeExponents B π' 0 u f₀').val :=
    (congrFun heq' (u + e')).trans (congrArg (fun a => (changeExponents B π' 0 a f₀').val)
      (add_sub_cancel_right u e'))
  have hH0 := hH'.to_characterBlocks hn hf' htransport'
  have hval := hinv (fun u => H' (u + e')) hH0
  change H' (ρ t + e') = (n : ℂ) ^ 2 • (changeExponents B π 0 t f₀).val at hval
  rwa [htadd', ← htransport t, htadd] at hval

end Langlands.KazhdanPatterson
