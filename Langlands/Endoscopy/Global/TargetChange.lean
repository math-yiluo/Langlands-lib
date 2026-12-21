import Langlands.Endoscopy.Global.JointMatching

/-! # Matching rows under a change of endoscopic target

A comparison of two targets `B`, `B'` of the same source `A`, one place at a time and on
the product over the archimedean places. -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F] {v : Place F}

namespace LocalLocus

open LocalTestData

variable {A B B' : LocalTestData v} {L : LocalLocus A B} {L' : LocalLocus A B'}

/-- Class representatives for one row, reused for a row of another locus with the same
image. -/
def Classes.transport {q : L.regular} {q' : L'.regular}
    (h : ∀ p, L'.image q'.val p ↔ L.image q.val p) (S : L'.Classes q') : L.Classes q where
  reps := S.reps
  in_image p hp := (h p).1 (S.in_image p hp)
  covers p hp := S.covers p ((h p).2 hp)
  unique := S.unique

/-- If the factors of `L'` at `q` are `c q ≠ 0` times those of `L` at `j q`, the two rows
have the same image. -/
theorem image_iff (d : L.Factors) (d' : L'.Factors) (j : L'.regular → L.regular)
    (c : L'.regular → ℂ) (hΔ : ∀ q p, d'.Δ q p = c q * d.Δ (j q) p) {q : L'.regular}
    (hc : c q ≠ 0) (p : A.Index) : L'.image q.val p ↔ L.image (j q).val p := by
  rw [← d'.support, ← d.support, hΔ, mul_ne_zero_iff]
  exact ⟨And.right, fun h => ⟨hc, h⟩⟩

/-- If the factors of `L'` at `q` are `c q` times those of `L` at `j q`, the rows agree up
to the same scalar. -/
theorem sum_comparison (d : L.Factors) (d' : L'.Factors) (a : A.OrbitalInputs)
    (j : L'.regular → L.regular) (c : L'.regular → ℂ)
    (hΔ : ∀ q p, d'.Δ q p = c q * d.Δ (j q) p) (q : L'.regular)
    (S : L.Classes (j q)) (S' : L'.Classes q) :
    sum d' a q S' = c q • sum d a (j q) S := by
  by_cases hc : c q = 0
  · rw [hc, zero_smul, sum]
    exact Finset.sum_eq_zero fun p _ => by rw [hΔ, hc, zero_mul, zero_smul]
  · rw [sum_independent d a (j q) S (S'.transport (image_iff d d' j c hΔ hc)), sum, sum,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [hΔ, mul_smul]

/-- Change of target: a match for `B` gives a match for `B'` when the stable orbital
integrals of `g'` and the factors of `L'` are those of `g` and `L` at `j q`, times the same
scalar. -/
theorem match_of_comparison (d : L.Factors) (d' : L'.Factors) (a : A.OrbitalInputs)
    (b : B.StableInputs) (b' : B'.StableInputs) (R : ∀ q, L.Classes q)
    (R' : ∀ q, L'.Classes q) (j : L'.regular → L.regular) (c : L'.regular → ℂ)
    (hΔ : ∀ q p, d'.Δ q p = c q * d.Δ (j q) p) {f : A.Test} {g : B.Test} {g' : B'.Test}
    (hg : ∀ q : L'.regular, b'.orbital q.val g' = c q * b.orbital (j q).val g)
    (h : ∀ q : L.regular, b.orbital q.val g = (matching d a b R).row q f) :
    ∀ q : L'.regular, b'.orbital q.val g' = (matching d' a b' R').row q f := by
  intro q
  rw [hg, h, row_eq_sum, row_eq_sum, sum_comparison d d' a j c hΔ q (R (j q)) (R' q)]
  rfl

end LocalLocus

namespace InfiniteData

variable {A B B' : InfiniteData F} {L : ∀ w, LocalLocus (A w) (B w)}
  {L' : ∀ w, LocalLocus (A w) (B' w)}

/-- The product of local row maps. -/
def regularMap (j : ∀ w, (L' w).regular → (L w).regular) (q : regular L') : regular L :=
  ⟨fun w => (j w (localRow q w)).val, fun w => (j w (localRow q w)).property⟩

theorem localRow_regularMap (j : ∀ w, (L' w).regular → (L w).regular) (q : regular L')
    (w : NumberField.InfinitePlace F) : localRow (regularMap j q) w = j w (localRow q w) := rfl

/-- The product of the local scalars. -/
def scalar (c : ∀ w, (L' w).regular → ℂ) (q : regular L') : ℂ := ∏ w, c w (localRow q w)

variable (d : ∀ w, (L w).Factors) (d' : ∀ w, (L' w).Factors)
  (j : ∀ w, (L' w).regular → (L w).regular) (c : ∀ w, (L' w).regular → ℂ)
  (hΔ : ∀ w q p, (d' w).Δ q p = c w q * (d w).Δ (j w q) p)

include hΔ in
theorem factor_comparison (q : regular L') (p : A.Index) :
    factor d' q p = scalar c q * factor d (regularMap j q) p := by
  simp only [factor, scalar, hΔ, Finset.prod_mul_distrib]
  rfl

/-- Representatives for `L'` copied from those of `L` along `j`, when no scalar vanishes. -/
def transportClasses (hc : ∀ w q, c w q ≠ 0) (R : ∀ w q, (L w).Classes q) :
    ∀ w q, (L' w).Classes q := fun w q =>
  (R w (j w q)).transport fun p => (LocalLocus.image_iff (d w) (d' w) (j w) (c w) (hΔ w)
    (hc w q) p).symm

variable {a : ∀ w, (A w).OrbitalInputs} (h : Integrals a)
  (b : ∀ w, (B w).StableInputs) (k : Integrals (fun w => (b w).toOrbitalInputs))
  (b' : ∀ w, (B' w).StableInputs) (k' : Integrals (fun w => (b' w).toOrbitalInputs))
  (R : ∀ w q, (L w).Classes q) (R' : ∀ w q, (L' w).Classes q)

theorem transportClasses_reps (hc : ∀ w q, c w q ≠ 0) (w : NumberField.InfinitePlace F)
    (q : (L' w).regular) :
    (transportClasses d d' j c hΔ hc R w q).reps = (R w (j w q)).reps := rfl

include hΔ in
/-- With representatives copied along `j`, the joint rows of `L'` are the scaled joint rows
of `L`, on all joint tests. -/
theorem row_comparison (hR : ∀ w q, (R' w q).reps = (R w (j w q)).reps) (q : regular L')
    (f : A.Test) :
    (matching d' h b' k' R').row q f = scalar c q * (matching d h b k R).row (regularMap j q) f := by
  have hs : sources R' q = sources R (regularMap j q) := by
    simp only [sources, hR]
    rfl
  rw [row_eq_sum, row_eq_sum]
  change (∑ p ∈ sources R' q, factor d' q p • h.orbital p) f = scalar c q *
    (∑ p ∈ sources R (regularMap j q), factor d (regularMap j q) p • h.orbital p) f
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum, hs]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    factor_comparison d d' j c hΔ, mul_assoc]

include hΔ in
/-- On pure tensors the joint rows compare for arbitrary representatives. -/
theorem row_comparison_pure (q : regular L') (f : ∀ w, (A w).Test) :
    (matching d' h b' k' R').row q (A.pure f) =
      scalar c q * (matching d h b k R).row (regularMap j q) (A.pure f) := by
  rw [row_pure, row_pure, scalar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [LocalLocus.row_eq_sum, LocalLocus.row_eq_sum,
    LocalLocus.sum_comparison (d w) (d' w) (a w) (j w) (c w) (hΔ w) _ (R w _) (R' w _)]
  rfl

/-- Local comparisons of stable orbital integrals multiply on pure tensors. -/
theorem stable_comparison_pure {g : ∀ w, (B w).Test} {g' : ∀ w, (B' w).Test}
    (hg : ∀ w (q : (L' w).regular),
      (b' w).orbital q.val (g' w) = c w q * (b w).orbital (j w q).val (g w))
    (q : regular L') :
    stable b' k' q.val (B'.pure g') = scalar c q * stable b k (regularMap j q).val (B.pure g) := by
  rw [stable_pure, stable_pure, scalar, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => hg w (localRow q w)

include hΔ in
/-- Change of target on joint tests: a match for `B` gives a match for `B'`, with
representatives copied along `j`. -/
theorem match_of_comparison (hR : ∀ w q, (R' w q).reps = (R w (j w q)).reps)
    {f : A.Test} {g : B.Test} {g' : B'.Test}
    (hg : ∀ q : regular L', stable b' k' q.val g' =
      scalar c q * stable b k (regularMap j q).val g)
    (hm : ∀ q : regular L, stable b k q.val g = (matching d h b k R).row q f) :
    ∀ q : regular L', stable b' k' q.val g' = (matching d' h b' k' R').row q f := by
  intro q
  rw [hg, hm, row_comparison d d' j c hΔ h b k b' k' R R' hR q f]

include hΔ in
/-- Change of target on pure tensors, from the local matches and local comparisons of
stable orbital integrals, for arbitrary representatives. -/
theorem match_pure_of_comparison {f : ∀ w, (A w).Test} {g : ∀ w, (B w).Test}
    {g' : ∀ w, (B' w).Test}
    (hg : ∀ w (q : (L' w).regular),
      (b' w).orbital q.val (g' w) = c w q * (b w).orbital (j w q).val (g w))
    (e : ∀ w (q : (L w).regular), (b w).orbital q.val (g w) =
      (LocalLocus.matching (d w) (a w) (b w) (R w)).row q (f w)) (q : regular L') :
    stable b' k' q.val (B'.pure g') = (matching d' h b' k' R').row q (A.pure f) :=
  matches_pure d' h b' k' R' (fun w => LocalLocus.match_of_comparison (d w) (d' w) (a w) (b w)
    (b' w) (R w) (R' w) (j w) (c w) (hΔ w) (hg w) (e w)) q

end InfiniteData
end Langlands.Endoscopy.Global
