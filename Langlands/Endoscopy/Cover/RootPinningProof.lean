import Langlands.Endoscopy.Cover.RootPinning

/-! # The pinning prescription on a regular fibre of the difference cover

This file proves `RootPinningStatement`. The auxiliary lemma `signVariation` computes the
tuple sign between two root tuples at the same point whose symmetric coordinate differences
are two systems of `a`-data; it is the inverse of `aDataChangeFactor`. -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u v

section
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {X : Type v} [AddCommGroup X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
  {R RH : Finset X} {χ : X → Kˣ → ℂˣ} {a b x y : X → Kˣ}
  {t : Multiplicative X →* Kˣ}

/-- Two root tuples at the same point, with symmetric coordinate differences `a` and `b`,
differ by the tuple sign `(aDataChangeFactor ρ R RH χ a b)⁻¹`. -/
private theorem signVariation (hS : IsGaloisRootSet ρ (R \ RH))
    (hχ : IsChiDatum ρ R χ) (ha : IsADatum ρ R a) (hb : IsADatum ρ R b)
    (hx : IsRootTuple ρ (R \ RH) t x) (hy : IsRootTuple ρ (R \ RH) t y)
    (hxa : ∀ α ∈ R \ RH, IsSymmetric ρ α → (x α : K) - (x (-α) : K) = a α)
    (hyb : ∀ α ∈ R \ RH, IsSymmetric ρ α → (y α : K) - (y (-α) : K) = b α) :
    tupleSign ρ (R \ RH) y x = (aDataChangeFactor ρ R RH χ a b)⁻¹ := by
  unfold tupleSign aDataChangeFactor
  rw [Finset.prod_filter, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl ?_
  intro O hO
  by_cases hs : IsSymmetric ρ O.out
  · rw [ite_eq_left hs, ite_eq_left hs]
    have hmem : O.out ∈ R \ RH := by
      obtain ⟨β, hβ, he⟩ := Finset.mem_image.mp hO
      obtain ⟨σ, hσ⟩ : ∃ σ, ρ σ β = O.out := Quotient.exact (O.out_eq.trans he.symm)
      rw [← hσ]
      exact hS.galois_mem σ β hβ
    have hR := (Finset.mem_sdiff.mp hmem).1
    have hq : y O.out / x O.out = b O.out / a O.out := by
      have he := (div_eq_div_iff (y (-O.out)).ne_zero (x (-O.out)).ne_zero).mp
        ((hy.ratio O.out hmem).trans (hx.ratio O.out hmem).symm)
      apply Units.ext
      rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val,
        div_eq_div_iff (x O.out).ne_zero (a O.out).ne_zero, ← hxa _ hmem hs, ← hyb _ hmem hs]
      rw [mul_sub, sub_mul, he, mul_comm (x O.out : K)]
    have hu : b O.out / a O.out ∈ pmRootFieldUnits ρ O.out := by
      intro σ hσ
      rw [Units.val_div_eq_div_val, map_div₀, ← hb.galois σ _ hR, ← ha.galois σ _ hR]
      rcases hσ with he | he
      · rw [he]
      · rw [he, ha.neg _ hR, hb.neg _ hR, neg_div_neg_eq]
    rw [hq, hχ.quadratic _ hR hs _ hu]
    split_ifs <;> simp
  · rw [ite_eq_right hs, ite_eq_right hs, inv_one]

end

set_option maxHeartbeats 800000 in
/-- The pinning prescription on a regular fibre of the difference cover exists and is unique,
changes with the `a`-data exactly by `aDataChangeFactor`, and compares with the algebraic
χ-character through `Δ_II` at every lift. -/
theorem rootPinning : RootPinningStatement.{u} := by
  intro roots diff vert F K _ _ _ G H _ _ T U i j f hG hH hi hj hT hU ρ R RH S
  let : TopologicalSpace F := ⊥
  let : TopologicalSpace K := ⊥
  obtain ⟨hS, hD⟩ := diff roots F K G H T U i j f hG hH hi hj hT hU
  refine ⟨hS, ?_⟩
  intro D χ hχ
  obtain ⟨hd, _, _, hl⟩ := hD χ hχ
  obtain ⟨hc, _, _, hf⟩ := vert F K T ↥S D _ hd
  refine ⟨hc, ?_⟩
  intro γH a v δ ha hr
  obtain ⟨θ, hθ, hθu⟩ := hc
  obtain ⟨⟨x, hx, hxa⟩, ht⟩ := hl γH a ha hr
  obtain ⟨p, hp, _⟩ := (ht x hx).1
  have hroots := roots F K G H T U i j f hG hH hi hj hT hU γH a χ ha hχ hr
  have hs := hroots.2.1
  have hII := hroots.2.2.1
  let t := pointValues F K T δ
  let r := tupleChi ρ S χ x
  have he (y) (hy : IsRootTuple ρ S t y) (q) (hq : D.IsTupleLift δ y q) :
      θ (D.toCover (1, q)) = tupleChi ρ S χ y := by
    rw [hθ.1]
    change (1 : ℂˣ) * D.orbitProduct (χ ∘ Subtype.val) q = _
    rw [one_mul]
    exact ((ht y hy).2 q hq).2.1
  have hδ (y) (hy : IsRootTuple ρ S t y) (q) (hq : D.IsTupleLift δ y q) :
      D.projection (D.toCover (1, q)) = δ := ((ht y hy).2 q hq).1
  have hΔ : deltaIIOf K i j f.hom a χ γH = (r : ℂ) := hII x hx (fun α h _ => hxa α h)
  let P := fun z : D.DoubleCover => if D.projection z = δ then
    ((θ z / r * v⁻¹ : ℂˣ) : ℂ) else 0
  have hP : D.HasRootPinning δ a v P := by
    refine ⟨?_, ?_, ?_⟩
    · intro e z
      have hz : D.projection (D.inl e * z) = D.projection z := by
        rw [map_mul, show D.projection (D.inl e) = 1 from map_one D.forgetLift, one_mul]
      unfold P
      rw [hz, map_mul, hθ.2]
      split
      · rw [mul_div_assoc, mul_assoc, Units.val_mul]
      · rw [mul_zero]
    · intro z hz
      exact ite_eq_right hz
    · intro y hy hya q hq
      have heq : tupleChi ρ S χ y = r := Units.ext ((hII y hy hya).symm.trans hΔ)
      unfold P
      rw [ite_eq_left (hδ y hy q hq), he y hy q hq, heq, div_self', one_mul]
  have huniq (P' : D.DoubleCover → ℂ) (hP' : D.HasRootPinning δ a v P') : P' = P := by
    funext z
    by_cases hz : D.projection z = δ
    · obtain ⟨e, rfl, _⟩ := (hf (D.toCover (1, p)) z).mp (hz.trans (hδ x hx p hp).symm)
      rw [hP'.1, hP.1, hP'.2.2 x hx (fun α h _ => hxa α h) p hp,
        hP.2.2 x hx (fun α h _ => hxa α h) p hp]
    · rw [hP'.2.1 z hz, hP.2.1 z hz]
  refine ⟨⟨P, hP, huniq⟩, ?_⟩
  intro P' hP'
  rw [huniq P' hP']
  constructor
  · intro b hb w
    have hbP : D.HasRootPinning δ b (v * aDataChangeFactor ρ R RH χ a b) P := by
      refine ⟨hP.1, hP.2.1, ?_⟩
      intro y hy hyb q hq
      have heq : tupleChi ρ S χ y / r = (aDataChangeFactor ρ R RH χ a b)⁻¹ :=
        (hs y x hy hx).trans (signVariation hS hχ ha hb hx hy (fun α h _ => hxa α h) hyb)
      unfold P
      rw [ite_eq_left (hδ y hy q hq), he y hy q hq, heq, mul_inv_rev]
    constructor
    · intro hw
      obtain ⟨y, hy, hyb⟩ := (hl γH b hb hr).1
      obtain ⟨q, hq, _⟩ := (ht y hy).1
      apply inv_injective
      apply Units.ext
      exact (hw.2.2 y hy (fun α h _ => hyb α h) q hq).symm.trans
        (hbP.2.2 y hy (fun α h _ => hyb α h) q hq)
    · rintro rfl
      exact hbP
  · intro ψ hψ z hz
    unfold P
    rw [ite_eq_left hz, hθu ψ hψ, hΔ]
    refine ⟨Units.ne_zero _, ?_⟩
    rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← Units.val_mul]
    congr 1
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_div, div_mul_cancel]

end Langlands.Endoscopy.Cover
