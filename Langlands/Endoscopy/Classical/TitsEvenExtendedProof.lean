import Langlands.Endoscopy.Classical.TitsEvenExtended
import Langlands.Endoscopy.Classical.TitsMatrixProof
import Langlands.Endoscopy.Classical.TitsEvenFullComparisonProof
import Langlands.Endoscopy.Classical.TitsEvenEpsilonProof
import Langlands.Endoscopy.Classical.TitsEvenActionProof

/-! # Pinned conjugation on the full even orthogonal Levis -/

namespace Langlands.Endoscopy.ClassicalTits.Even

open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic leviEquiv leviEquiv_apply)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

namespace Extended

section Levi

variable {m : ℕ}

/-- In the rational model the two cosets occur precisely for stable flags. -/
private theorem rational_levi {F : Type u} [Field F] [CharZero F] {d : Fˣ}
    (s : StandardFlag m d) (g : EvenOrthogonal.full m d) :
    g ∈ s.levi ↔ ∃ y : s.connectedM, ∃ b : Bool,
      (b = true → s.wing = none ∨ s.cuts.last = m) ∧
      g = y.val * (if b then EvenOrthogonal.epsilon m d else 1) := by
  obtain ⟨-, hstable, -, hs, hu⟩ := EvenOrthogonal.parabolicComponentStatement F m d s
  by_cases h : s.Stable
  · rw [((hs h).2.2.1).2.2 g]
    constructor
    · rintro (hg | ⟨y, hy, rfl⟩)
      · exact ⟨⟨g, hg⟩, false, by simp, (mul_one g).symm⟩
      · exact ⟨⟨y, hy⟩, true, fun _ => hstable.mp h, rfl⟩
    · rintro ⟨y, _ | _, -, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨_, y.property, rfl⟩
  · rw [(hu h).2.1]
    constructor
    · exact fun hg => ⟨⟨g, hg⟩, false, by simp, (mul_one g).symm⟩
    · rintro ⟨y, _ | _, hb, rfl⟩
      · simp
      · exact (h (hstable.mpr (hb rfl))).elim

/-- The two comparison maps agree on the connected Levi, since they have the same
entries in the rational coordinates. -/
private theorem fullM_iff {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) {d : F.Carrierˣ} (ε : fullPoints m d)
    (hε : ε.val.val = epsilonMatrix m) (s : StandardFlag m d) (h : fullPoints m d) :
    h ∈ fullM s ↔ ∃ x : points m d, x ∈ (standardParabolic F s).M ∧ ∃ b : Bool,
      (b = true → s.wing = none ∨ s.cuts.last = m) ∧
      h.val = x.val * (if b then ε.val else 1) := by
  have : CharZero F.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective
  obtain ⟨e, he, -, heε, heM⟩ := fullComparison F m d
  have hreflection : e (EvenOrthogonal.epsilon m d) = ε :=
    Subtype.ext (Units.ext (heε.trans hε.symm))
  have agree (y : s.connectedM) : (e y.val).val = (leviEquiv F s y).val.val := by
    apply Units.ext
    ext i j
    obtain ⟨i, rfl⟩ := (EvenOrthogonal.MatrixModel.Comparison.coordEquiv m).surjective i
    obtain ⟨j, rfl⟩ := (EvenOrthogonal.MatrixModel.Comparison.coordEquiv m).surjective j
    exact (he y.val i j).trans (leviEquiv_apply F s y i j).symm
  obtain ⟨g, rfl⟩ := e.surjective h
  rw [← (heM s).2, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, rational_levi]
  have eq (y : s.connectedM) (b : Bool) :
      (e (y.val * (if b then EvenOrthogonal.epsilon m d else 1))).val =
        (leviEquiv F s y).val.val * (if b then ε.val else 1) := by
    cases b <;> simp [map_mul, hreflection, agree]
  constructor
  · rintro ⟨y, b, hb, rfl⟩
    exact ⟨_, (leviEquiv F s y).property, b, hb, eq y b⟩
  · rintro ⟨x, hx, b, hb, hg⟩
    obtain ⟨y, hy⟩ := (leviEquiv F s).surjective ⟨x, hx⟩
    refine ⟨y, b, hb, e.injective (Subtype.ext ?_)⟩
    rw [eq, hy]
    exact hg

end Levi

section Monomial

variable {n : ℕ} (K : Type v) [Field K]

private theorem swap_coeff (j : Coord .even n) : coeff .even K (swapLast n) j = 1 := by
  have h (i : Fin n) : crossings (swapLast n) i = 0 := by
    rw [crossings, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _
    simp only [swapLast, Equiv.refl_apply, decide_eq_true_eq]
    omega
  rcases coord_cases .even j with ⟨i, rfl⟩ | ⟨hk, i, rfl⟩ | ⟨hl, hr⟩
  · simp [coeff_left, leading, h]
  · simp [coeff_rev_left .even K hk, leading, h]
  · have hj : j.val < 2 * n := j.isLt
    rw [Fin.val_rev] at hr
    simp only [Kind.dim] at hr
    omega

/-- In type D both columns in a pair have the same coefficient, a sign. -/
private theorem paired_coeff (a : Signed n) (i : Fin n) :
    coeff .even K a (left .even i).rev = coeff .even K a (left .even i) := by
  simp [coeff_rev_left .even K (by decide), coeff_left, leading, ← inv_pow]

private theorem coeff_exchange (a : Signed n) (j : Coord .even n) :
    coeff .even K a (row .even (swapLast n) j) = coeff .even K a j := by
  rcases coord_cases .even j with ⟨i, rfl⟩ | ⟨hk, i, rfl⟩ | ⟨hl, hr⟩
  · rw [row_left]
    split <;> simp [swapLast, paired_coeff]
  · rw [row_rev_left .even hk]
    split <;> simp [swapLast, paired_coeff]
  · rw [row_middle .even _ _ hl hr]

/-- A signed permutation fixing the last axis commutes with its sign change,
including at the level of the pinned matrices. -/
theorem matrix_commutes (a : Signed n) (ha : ∀ i : Fin n, i.val + 1 = n → a.perm i = i) :
    matrix .even K a * matrix .even K (swapLast n) =
      matrix .even K (swapLast n) * matrix .even K a := by
  have hcomp : a.comp (swapLast n) = (swapLast n).comp a := by
    ext i
    · rfl
    · have hi : (a.perm i).val + 1 = n ↔ i.val + 1 = n := by
        constructor
        · intro h
          have he := a.perm.injective (ha (a.perm i) h)
          rwa [he] at h
        · intro h
          rwa [ha i h]
      simp [Signed.comp, swapLast, hi, Bool.xor_comm]
  have valid (b : Signed n) : b.valid .even := fun h => by cases h
  ext i j
  rw [matrix_mul_matrix_apply, matrix_mul_matrix_apply, ← row_comp a (valid _),
    ← row_comp (swapLast n) (valid _), hcomp, swap_coeff, swap_coeff, coeff_exchange,
    mul_one, one_mul]

end Monomial

section Frame

variable {F : Type u} [Field F] [NeZero (2 : F)] {m : ℕ} {d : Fˣ}
  {K : Type v} [Field K] [CharZero K] [Algebra F K] {r : K} (hr : r ^ 2 = algebraMap F K d)

private theorem conj_mul {R : Type*} [Monoid R] (B : Rˣ) (x y : R) :
    (B⁻¹).val * (x * y) * B.val = (B⁻¹).val * x * B.val * ((B⁻¹).val * y * B.val) := by
  simp only [mul_assoc, Units.mul_inv_cancel_left]

private theorem conj_injective {R : Type*} [Monoid R] (B : Rˣ) :
    Function.Injective (fun x : R => (B⁻¹).val * x * B.val) := by
  intro x y eq
  have h := congrArg (fun z : R => B.val * z * (B⁻¹).val) eq
  simpa only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] using h

private theorem read_mul (g h : fullPoints m d) :
    (fullFrame m d r hr).read (g * h) =
      (fullFrame m d r hr).read g * (fullFrame m d r hr).read h := by
  simp only [fullFrame, Subgroup.coe_mul, Units.val_mul, Matrix.map_mul]
  exact conj_mul (splitting m d r hr) _ _

private theorem read_injective : Function.Injective (fullFrame m d r hr).read := by
  intro g h eq
  have hmap : g.val.val.map (algebraMap F K) = h.val.val.map (algebraMap F K) :=
    conj_injective (splitting m d r hr) eq
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact (algebraMap F K).injective (congrFun (congrFun hmap i) j)

end Frame

private theorem append_factor {G : Type*} [Group G] {ε g x y : G}
    (h : g * ε = ε * g) (hxy : g * x * g⁻¹ = y) (b : Bool) :
    g * (x * (if b then ε else 1)) * g⁻¹ = y * (if b then ε else 1) := by
  have hc : Commute g ε := h
  cases b
  · simpa using hxy
  · simp only [↓reduceIte]
    rw [← mul_assoc, mul_assoc (g * x), ← hc.inv_left.eq, ← mul_assoc, hxy]

end Extended

open Extended

/-- The pinned chart actions extend to the disconnected Levis by fixing the
reflection on the right, for lifts in either component of the orthogonal group. -/
theorem extendedActionStatement : ExtendedActionStatement.{u,v} := by
  intro p hp F m d
  obtain ⟨ε, hε, -, -, -, hread⟩ := epsilon.{u,v} F m d
  refine ⟨ε, hε, fullM_iff F ε hε, ?_⟩
  intro K hK hzero hAlg r hr
  have comm (a : Signed (m + 1)) (ha : ∀ i : Fin (m + 1), i.val + 1 = m + 1 → a.perm i = i)
      (g : fullPoints m d) (hg : (fullFrame m d r hr).read g = matrix .even K a) :
      g * ε = ε * g := by
    apply read_injective hr
    rw [read_mul, read_mul, hg, (hread K r hr).2, matrix_commutes K a ha]
  obtain ⟨hblock, hwing, -⟩ := actionStatement F m d K r hr
  refine ⟨comm, ?_, ?_⟩
  · intro s t hs ht es hes et het B z a ha g hg
    obtain ⟨g', hg', -, hconj⟩ := hblock s t hs ht es hes et het B z a ha
    have eq : g' = g := read_injective hr (hg'.trans hg.symm)
    subst g'
    have fix (i : Fin (m + 1)) (hi : i.val + 1 = m + 1) : a.perm i = i :=
      (ha.2.2.2 i (by have := SplitBC.last_le s.cuts; omega)).1
    intro x h b
    exact append_factor (congrArg Subtype.val (comm a fix g hg)) (hconj x h) b
  · intro c c' w w' o _ hw hw' es hes et het B a ha fix g hg
    obtain ⟨g', hg', -, hconj⟩ := hwing c c' w w' o hw hw' es hes et het B a ha
    have eq : g' = g := read_injective hr (hg'.trans hg.symm)
    subst g'
    have hc : g * ε = ε * g := by
      refine comm _ ?_ g hg
      split <;> exact fix
    intro x b
    exact append_factor (congrArg Subtype.val hc) (hconj x) b

end Langlands.Endoscopy.ClassicalTits.Even
