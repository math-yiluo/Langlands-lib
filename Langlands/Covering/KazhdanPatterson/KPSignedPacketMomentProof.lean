import Langlands.Covering.KazhdanPatterson.KPSignedPacketMomentStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteLineMomentProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoTameExpansion

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open RankTwoMoments KPTraceCoverData

variable {W I J A L : Type} {z : I → W → Pair} {x : J → W → Pair} {y : W → Pair}
  {a : I → ℂ} {b : J → ℂ} {t u : List (W × ℕ × ℤ) → ℂ}

/-- Pass from an expansion on joint support to an expansion on the whole
ambient index type, including the terms killed by the particular test. -/
theorem KPTraceCoverData.TameDiscreteExpansion.wordSum {P : A → Prop} {c : A → I → ℂ}
    {v : A → List (W × ℕ × ℤ) → ℂ} {source : I → W → Pair → Prop} {s : Set I}
    (h : TameDiscreteExpansion P c v source s (fun i => z i.val)) {r : A} (hr : P r) :
    KPDiscreteWordSum z (c r) (v r) := by
  obtain ⟨hs, ⟨R, hR⟩, hw⟩ := h
  have hi (i : I) (hn : c r i ≠ 0) : i ∈ s := (hs i).mpr ⟨r, hr, hn⟩
  refine ⟨⟨R, fun i hn w => (hR ⟨i, hi i hn⟩ w).2⟩, fun l => ?_⟩
  refine (Function.Injective.hasSum_iff (g := fun i : s => i.val) Subtype.val_injective ?_).mp
    ((hw r hr).2 l)
  intro i hn
  have hz : c r i = 0 := by
    by_contra hc
    exact hn ⟨⟨i, hi i hc⟩, rfl⟩
  simp only [hz, mul_zero]

/-- Take the signed sum while retaining both discrete index types. -/
theorem KPDiscreteWordSum.sub (hz : KPDiscreteWordSum z a t) (hx : KPDiscreteWordSum x b u) :
    KPDiscreteWordSum (Sum.elim z x) (Sum.elim a (fun j => -b j)) (fun l => t l - u l) := by
  obtain ⟨⟨R,hR⟩,ht⟩ := hz
  obtain ⟨⟨S,hS⟩,hu⟩ := hx
  refine ⟨⟨fun w => max (R w) (S w), ?_⟩, fun l => ?_⟩
  · rintro (i | j) hn w
    · exact ⟨(hR i hn w).1, (hR i hn w).2.trans (le_max_left _ _)⟩
    · have h := hS j (neg_ne_zero.mp hn) w
      exact ⟨h.1, h.2.trans (le_max_right _ _)⟩
  · simp only [sub_eq_add_neg]
    refine HasSum.sum (ht l) ?_
    simpa only [Function.comp_def, Sum.elim_inr, mul_neg] using (hu l).neg

/-- Isolate any injection with the specified image on the support. -/
theorem KPDiscreteWordSum.moment (hz : KPDiscreteWordSum z a t) (w₀ : W)
    (hy : ∀ w, Hermitian (y w)) (ht : LineTrace t) {i : A → I}
    (hi : KPDiscreteWordFibre z a y i) : KPDiscreteHeckeMoment W (a ∘ i) := by
  classical
  obtain ⟨⟨R, hR⟩, hs⟩ := hz
  let B := {k : I // k ∉ Set.range i ∧ a k ≠ 0}
  let e : A ⊕ B → I := Sum.elim i Subtype.val
  have he : Function.Injective e := by
    rintro (k | k) (m | m) h
    · exact congrArg Sum.inl (hi.1 h)
    · exact (m.property.1 ⟨k,h⟩).elim
    · exact (k.property.1 ⟨m,h.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  let v (k : A ⊕ B) := if a (e k) = 0 then y else z (e k)
  refine kpDiscreteLineMoment W A B w₀ v y (fun w => max (R w) ‖RankTwoMoments.trace (y w)‖)
    ?_ hy ?_ ?_ (a ∘ i) (fun k => a k.val) t ht ?_
  · intro k w
    unfold v
    split
    · exact ⟨hy w, le_max_right _ _⟩
    · next hn => exact ⟨(hR _ hn w).1, (hR _ hn w).2.trans (le_max_left _ _)⟩
  · intro k w
    unfold v
    split
    · exact ⟨rfl, rfl⟩
    · next hn => exact (hi.2 _ hn).mp ⟨k,rfl⟩ w
  · intro k
    have hv : v (.inr k) = z k.val := ite_eq_right k.property.2
    rw [hv]
    exact not_forall.mp (fun h => k.property.1 ((hi.2 _ k.property.2).mpr h))
  · intro l
    let f (k : I) := word l (z k) * a k
    have h : HasSum (f ∘ e) (t l) := by
      refine (he.hasSum_iff ?_).mpr (hs l)
      intro k hk
      have ha : a k = 0 := by
        by_contra hn
        have hi' : k ∉ Set.range i := by
          rintro ⟨m,rfl⟩
          exact hk ⟨.inl m,rfl⟩
        exact hk ⟨.inr ⟨k,hi',hn⟩,rfl⟩
      exact (congrArg (_ * ·) ha).trans (mul_zero _)
    refine h.congr_fun fun k => ?_
    have hc : Sum.elim (a ∘ i) (fun k : B => a k.val) k = a (e k) := by cases k <;> rfl
    simp only [Function.comp_apply, f, hc, v]
    by_cases hn : a (e k) = 0 <;> simp [hn]

/-- The two injections can be fixed independently of the tests. -/
theorem kpSignedPacketMoment : KPSignedPacketMomentStatement := by
  intro W I J A L w₀ y hy z x a b t u hz hx ht i j hi hj p hp hq
  let g : A ⊕ L → I ⊕ J := Sum.map i j
  let c : I ⊕ J → ℂ := Sum.elim a (fun k => -b k)
  have he : p = c ∘ g := by
    funext k
    cases k with
    | inl k => exact hp k
    | inr k => exact hq k
  rw [he]
  refine (hz.sub hx).moment w₀ hy ht (i := g) ⟨?_,?_⟩
  · rintro (k | k) (m | m) h
    · exact congrArg Sum.inl (hi.1 (Sum.inl.inj h))
    · exact nomatch h
    · exact nomatch h
    · exact congrArg Sum.inr (hj.1 (Sum.inr.inj h))
  · rintro (k | k) hn
    · refine Iff.trans ?_ (hi.2 k hn)
      constructor
      · rintro ⟨(m | m),h⟩
        · exact ⟨m, Sum.inl.inj h⟩
        · exact nomatch h
      · rintro ⟨m,rfl⟩
        exact ⟨.inl m,rfl⟩
    · refine Iff.trans ?_ (hj.2 k (neg_ne_zero.mp hn))
      constructor
      · rintro ⟨(m | m),h⟩
        · exact nomatch h
        · exact ⟨m, Sum.inr.inj h⟩
      · rintro ⟨m,rfl⟩
        exact ⟨.inr m,rfl⟩

end Langlands.KazhdanPatterson
