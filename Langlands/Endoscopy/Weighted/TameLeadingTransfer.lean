import Langlands.Endoscopy.Weighted.FacetFixedGradeProof
import Langlands.Endoscopy.Weighted.FacetTestPair
import Langlands.Endoscopy.Weighted.RootLeading
import Langlands.Endoscopy.Weighted.TameFrobeniusExponent
import Langlands.Endoscopy.Weighted.TameRootStage

/-! # Multiplicative transfer by the leading term in a tame field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TameGrading

open LocalGalois.Separable Henniart.Laumon IsLocalRing

universe v u u'

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B)

/-- Multiplication of the distinguished residue lifts follows from uniqueness
of roots of unity of order prime to the residue characteristic. -/
theorem teich_mul {x y : AlgebraicClosure k} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.teich (x * y) = P.teich x * P.teich y := by
  obtain ⟨m, hm, hm'⟩ := P.teich_order x hx
  obtain ⟨n, hn, hn'⟩ := P.teich_order y hy
  obtain ⟨l, hl, hl'⟩ := P.teich_order (x * y) (mul_ne_zero hx hy)
  let M := Nat.card k ^ m - 1
  let N := Nat.card k ^ n - 1
  let L := Nat.card k ^ l - 1
  have hp := CharP.char_is_prime k (ringChar k)
  have hu : ¬ringChar k ∣ L * (M * N) := by
    rw [hp.dvd_mul, hp.dvd_mul]
    exact not_or.mpr ⟨(frobeniusIndex k l hl).prop.2,
      not_or.mpr ⟨(frobeniusIndex k m hm).prop.2, (frobeniusIndex k n hn).prop.2⟩⟩
  refine fixedFieldIntegers_eq_of_pow_eq_one_of_residue_eq (A.isUnit_natCast hu) ?_ ?_ ?_
  · rw [pow_mul, hl', one_pow]
  · have hxy : (P.teich x * P.teich y) ^ (M * N) = 1 := by
      rw [mul_pow, pow_mul, hm', one_pow, mul_comm M N, pow_mul, hn', one_pow, one_mul]
    rw [mul_comm L, pow_mul, hxy, one_pow]
  · apply B.residue.injective
    rw [P.residue_teich, map_mul, map_mul, P.residue_teich, P.residue_teich]

/-- The preferred representatives multiply exactly, including at nonintegral depths. -/
theorem sectionAt_mul {r s : ℚ} (hr : ¬ringChar k ∣ r.den) (hs : ¬ringChar k ∣ s.den)
    {x y : AlgebraicClosure k} (hx : x ≠ 0) (hy : y ≠ 0) :
    (P.sectionAt (r + s) (not_dvd_den_add hr hs) (x * y)).val =
      (P.sectionAt r hr x).val * (P.sectionAt s hs y).val := by
  apply Subtype.ext
  rw [P.sectionAt_val, IntermediateField.coe_mul, P.sectionAt_val, P.sectionAt_val,
    B.power_add hr hs, P.teich_mul hx hy, show (P.teich x * P.teich y).val =
      (P.teich x).val * (P.teich y).val from rfl, map_mul]
  exact mul_mul_mul_comm _ _ _ _

private theorem depth_exists (x : B.tameFieldˣ) : ∃ r : ℚ, P.graded.val x.val = r := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (P.graded.val.ne_top_iff.mpr x.ne_zero)
  exact ⟨r, hr.symm⟩

private theorem tame_depth {x : B.tameField} {r : ℚ} (hv : P.graded.val x = r) :
    ¬ringChar k ∣ r.den := by
  rw [Algebra.ringChar_eq k (AlgebraicClosure k)]
  exact P.graded.tame r x hv

private theorem leading_ne_zero {r : ℚ} (x : P.graded.piece r) (hv : P.graded.val x.val = r) :
    P.graded.reduce r x ≠ 0 := by
  rw [Ne, P.graded.ker_reduce, hv]
  exact lt_irrefl _

private theorem section_ne_zero {r : ℚ} (hr : ¬ringChar k ∣ r.den)
    {z : AlgebraicClosure k} (hz : z ≠ 0) : (P.sectionAt r hr z).val ≠ 0 := by
  intro h
  have he : P.sectionAt r hr z = 0 := Subtype.ext h
  exact hz ((P.reduce_sectionAt r hr z).symm.trans (by rw [he, map_zero]))

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'} (Q : TameGrading B')

private def liftUnit (x : B.tameFieldˣ) : B'.tameFieldˣ :=
  let r := (P.depth_exists x).choose
  have hv : P.graded.val x.val = r := (P.depth_exists x).choose_spec
  let a : P.graded.piece r := ⟨x.val, (P.graded.mem_piece r x.val).mpr hv.ge⟩
  Units.mk0 (Q.sectionAt r (P.tame_depth hv) (P.graded.reduce r a)).val
    (Q.section_ne_zero _ (P.leading_ne_zero a hv))

private theorem liftUnit_val (x : B.tameFieldˣ) {r : ℚ} (hv : P.graded.val x.val = r)
    (hr : ¬ringChar k ∣ r.den) (hx : x.val ∈ P.graded.piece r) :
    (P.liftUnit Q x).val = (Q.sectionAt r hr (P.graded.reduce r ⟨x.val, hx⟩)).val := by
  have he : (P.depth_exists x).choose = r :=
    WithTop.coe_injective ((P.depth_exists x).choose_spec.symm.trans hv)
  subst r
  rfl

private theorem liftUnit_mul (x y : B.tameFieldˣ) :
    P.liftUnit Q (x * y) = P.liftUnit Q x * P.liftUnit Q y := by
  obtain ⟨r, hv⟩ := P.depth_exists x
  obtain ⟨s, hw⟩ := P.depth_exists y
  have hr := P.tame_depth hv
  have hs := P.tame_depth hw
  have hx := (P.graded.mem_piece r x.val).mpr hv.ge
  have hy := (P.graded.mem_piece s y.val).mpr hw.ge
  have hxy : P.graded.val (x * y).val = ↑(r + s) := by
    rw [Units.val_mul, P.graded.val.map_mul, hv, hw, WithTop.coe_add]
  apply Units.ext
  rw [Units.val_mul (P.liftUnit Q x) (P.liftUnit Q y), P.liftUnit_val Q (x * y) hxy (not_dvd_den_add hr hs) (P.graded.mul_mem_piece hx hy),
    P.liftUnit_val Q x hv hr hx, P.liftUnit_val Q y hw hs hy]
  change (Q.sectionAt (r + s) _
    (P.graded.reduce (r + s) ⟨x.val * y.val, P.graded.mul_mem_piece hx hy⟩)).val = _
  rw [P.reduce_mul hx hy]
  exact Q.sectionAt_mul hr hs (P.leading_ne_zero ⟨x.val, hx⟩ hv) (P.leading_ne_zero ⟨y.val, hy⟩ hw)

/-- Replace a nonzero element by the preferred representative of its leading
term over the other framed field. -/
def leadingTransfer : B.tameFieldˣ →* B'.tameFieldˣ where
  toFun := P.liftUnit Q
  map_mul' := P.liftUnit_mul Q
  map_one' := by
    have h := P.liftUnit_mul Q 1 1
    rw [one_mul] at h
    exact (mul_left_cancel ((mul_one _).trans h)).symm

theorem leadingTransfer_val (x : B.tameFieldˣ) {r : ℚ} (hv : P.graded.val x.val = r)
    (hr : ¬ringChar k ∣ r.den) (hx : x.val ∈ P.graded.piece r) :
    (P.leadingTransfer Q x).val = (Q.sectionAt r hr (P.graded.reduce r ⟨x.val, hx⟩)).val :=
  P.liftUnit_val Q x hv hr hx

theorem sameGradedTerm_leadingTransfer (x : B.tameFieldˣ) :
    SameGradedTerm P.graded Q.graded x.val (P.leadingTransfer Q x).val := by
  obtain ⟨r, hv⟩ := P.depth_exists x
  have hx := (P.graded.mem_piece r x.val).mpr hv.ge
  have hr := P.tame_depth hv
  rw [P.leadingTransfer_val Q x hv hr hx]
  exact SameGradedTerm.of_nonzero (hx := hx) (hy := (Q.sectionAt r hr _).property)
    (P.leading_ne_zero ⟨x.val, hx⟩ hv) rfl (Q.reduce_sectionAt _ _ _)

/-- Any two units with equal leading terms have equal preferred images in a third field. -/
theorem leadingTransfer_eq_of_sameGradedTerm {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] {A₀ : FieldFrame k E}
    {B₀ : TameFrame A₀} (R : TameGrading B₀) {x : B.tameFieldˣ} {y : B'.tameFieldˣ}
    (h : SameGradedTerm P.graded Q.graded x.val y.val) :
    P.leadingTransfer R x = Q.leadingTransfer R y := by
  obtain ⟨r, hv⟩ := P.depth_exists x
  have hw := h.1.symm.trans hv
  have hx := (P.graded.mem_piece r x.val).mpr hv.ge
  have hy := (Q.graded.mem_piece r y.val).mpr hw.ge
  have hr := P.tame_depth hv
  apply Units.ext
  rw [P.leadingTransfer_val R x hv hr hx, Q.leadingTransfer_val R y hw hr hy, h.2 r hx hy]

/-- The discrepancy between an actual matched unit and the preferred transfer
has trivial leading term. -/
theorem leadingTransfer_discrepancy {x : B.tameFieldˣ} {y : B'.tameFieldˣ}
    (h : SameGradedTerm P.graded Q.graded x.val y.val) :
    Q.leadingTransfer Q (y / P.leadingTransfer Q x) = 1 := by
  have he := P.leadingTransfer_eq_of_sameGradedTerm Q Q (P.sameGradedTerm_leadingTransfer Q x)
  rw [map_div, ← he, P.leadingTransfer_eq_of_sameGradedTerm Q Q h, div_self']

/-- In odd residue characteristic the comparison preserves the signs in
relations between pinned Weyl representatives. -/
theorem leadingTransfer_neg_one (hne : (-1 : AlgebraicClosure k) ≠ 1) :
    P.leadingTransfer Q (-1) = -1 := by
  let z := P.leadingTransfer Q (-1)
  have he : z.val * z.val = 1 := by
    rw [← Units.val_mul]
    dsimp only [z]
    rw [← map_mul, neg_mul_neg, one_mul, map_one, Units.val_one]
  apply Units.ext
  rcases mul_self_eq_one_iff.mp he with h | h
  · exfalso
    have ha := P.sameGradedTerm_leadingTransfer Q (-1)
    change SameGradedTerm P.graded Q.graded (-1) z.val at ha
    rw [h] at ha
    have hp : (1 : B.tameField) ∈ P.graded.piece 0 := (P.graded.mem_piece _ _).mpr (by simp)
    have hq : (1 : B'.tameField) ∈ Q.graded.piece 0 := (Q.graded.mem_piece _ _).mpr (by simp)
    have hr := ha.2 0 ((P.graded.piece 0).neg_mem hp) hq
    change P.graded.reduce 0 (-⟨1, hp⟩) = _ at hr
    rw [map_neg, Facet.reduce_one_at_zero P, Facet.reduce_one_at_zero Q] at hr
    exact hne hr
  · exact h

/-- Equivariance for any pair of realizations of a common tame operator. -/
theorem leadingTransfer_galois {τ : TameOperator k} {σ : Gal(B.tameField/F)}
    {σ' : Gal(B'.tameField/L)} (hσ : τ.Realizes B σ) (hσ' : τ.Realizes B' σ')
    {x y : B.tameFieldˣ} (he : σ x.val = y.val) :
    σ' (P.leadingTransfer Q x).val = (P.leadingTransfer Q y).val := by
  obtain ⟨r, hv⟩ := P.depth_exists x
  have hw : P.graded.val y.val = r := by rw [← he, P.val_invariant, hv]
  have hx := (P.graded.mem_piece r x.val).mpr hv.ge
  have hy := (P.graded.mem_piece r y.val).mpr hw.ge
  have hr := P.tame_depth hv
  have ha : P.onPiece σ r ⟨x.val, hx⟩ = ⟨y.val, hy⟩ := Subtype.ext he
  rw [P.leadingTransfer_val Q x hv hr hx, P.leadingTransfer_val Q y hw hr hy,
    tameEquivariance Q τ σ' hσ', ← P.reduce_onPiece tameEquivariance τ σ hσ, ha]

end Langlands.Endoscopy.Weighted.TameGrading
