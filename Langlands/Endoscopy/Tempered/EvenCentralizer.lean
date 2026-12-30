import Langlands.Endoscopy.Tempered.EvenCentralizerStatement
import Langlands.Endoscopy.Classical.TitsEvenGeometryProof
import Langlands.Endoscopy.Classical.TitsEvenFullTopology
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section
namespace Langlands.Endoscopy.Tempered
open ClassicalTits ClassicalTits.Even ClassicalTits.Even.Geometry
open EvenOrthogonal.MatrixModel hiding Coord turn
open SelfDualBlocks
open scoped Langlands.PadicField.CanonicalLocalField _root_.Matrix

universe u v
namespace LeviTorus
variable {F : Type u} [Field F] [CharZero F] {K : Type v} [Field K] [CharZero K]
    [Algebra F K] {m n : ℕ} {d : Fˣ} {r : K}

private abbrev transport (σ : K ≃ₐ[F] K) : MatGL n K →* MatGL n K :=
  Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom

omit [CharZero F] [CharZero K] in
private theorem fixed [IsGalois F K] (A : MatGL n K)
    (h : ∀ σ : K ≃ₐ[F] K, transport σ A = A) : ∃ g : MatGL n F, bc K g = A := by
  have he (i j : I n) : ∃ x : F, algebraMap F K x = A.val i j := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) _).mpr
    intro σ
    exact congrArg (fun B : MatGL n K => B.val i j) (h σ)
  choose a ha using he
  let X : Matrix (I n) (I n) F := Matrix.of a
  have hx : X.map (algebraMap F K) = A.val := Matrix.ext ha
  have hd : X.det ≠ 0 := by
    intro hz
    have := congrArg (algebraMap F K) hz
    rw [RingHom.map_det, map_zero] at this
    change (X.map (algebraMap F K)).det = 0 at this
    rw [hx] at this
    exact (Matrix.GeneralLinearGroup.det A).ne_zero this
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero X hd, Units.ext hx⟩

omit [CharZero F] in
private theorem transport_wing (σ : K ≃ₐ[F] K) (hr : r ≠ 0) :
    transport σ (wingBasis m r hr) = wingBasis m (σ r) ((map_ne_zero σ).mpr hr) := by
  apply Units.ext
  ext i j
  change σ ((wingBasis m r hr).val i j) = _
  simp [wingBasis_apply, wingMap_apply, Pi.single_apply, apply_ite σ, map_ofNat]

omit [CharZero F] [CharZero K] in
private theorem transport_diag (σ : K ≃ₐ[F] K) (x : Lattice n) (t : Kˣ) :
    transport σ (diag K x t) = diag K x (Units.map σ.toMonoidHom t) := by
  apply Units.ext
  change (diag K x t).val.map σ = _
  rw [diag_val, diag_val]
  change (torus .even K x t).map σ = torus .even K x (Units.map σ.toMonoidHom t)
  rw [torus, torus, Matrix.diagonal_map (map_zero σ)]
  simp [map_zpow₀]

private def axis (i : Fin n) : Lattice n := Pi.single i 1

omit [CharZero K] in
private theorem swap_inv (t : Kˣ) :
    swapMatrix m * diag K (axis (Fin.last m)) t⁻¹ =
      diag K (axis (Fin.last m)) t * swapMatrix m := by
  have h : (swapLast _).act (axis (Fin.last m)) = -axis (Fin.last m) := by
    ext i
    by_cases hi : i.val = m
    · rw [(last_iff _).mp hi]; simp [axis, swapLast, Signed.act]
    · simp [axis, swapLast, Signed.act, hi, mt (last_iff _).mpr hi]
  rw [swap_diag, h]
  congr 1
  apply Units.ext
  rw [diag_val, diag_val, torus, torus]
  congr 1
  funext j
  rcases halves j with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [exponent_left, exponent_rev_left .even (by decide)]

/-- The norm-one parameter on the last pair gives a rational point even when
the two lines of this pair are exchanged by Galois. -/
private theorem nonsplit [IsGalois F K] (hr : r ^ 2 = algebraMap F K d.val)
    (hs : ¬IsSquare d.val) :
    ∃ (t : Kˣ) (z : points m d), t.val ≠ 1 ∧ t.val ≠ -1 ∧
      (frame m d r hr).read z = torus .even K (axis (Fin.last m)) t := by
  have hr0 : r ≠ 0 := root_ne_zero hr
  have hp : 1 + r ≠ 0 := by
    intro h
    apply hs
    exact (Geometry.sq_iff hr).mpr ⟨-1, by rw [map_neg, map_one]; linear_combination -h⟩
  have hn : 1 - r ≠ 0 := by
    intro h
    exact hs ((Geometry.sq_iff hr).mpr ⟨1, by rw [map_one]; exact sub_eq_zero.mp h⟩)
  let t := Units.mk0 ((1 + r) / (1 - r)) (div_ne_zero hp hn)
  let W := wingBasis m r hr0
  let X := diag K (axis (Fin.last m)) t
  have hinv (σ : K ≃ₐ[F] K) :
      transport σ (W * X * W⁻¹) = W * X * W⁻¹ := by
    have hσ : (σ r) ^ 2 = r ^ 2 := by rw [← map_pow, hr, σ.commutes]
    rw [map_mul, map_mul, map_inv]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hσ with h | h
    · have hw : transport σ W = W := by
        unfold W
        rw [transport_wing]
        congr
      have ht : Units.map σ.toMonoidHom t = t := by
        apply Units.ext
        change σ ((1 + r) / (1 - r)) = _
        simp [t, h]
      unfold X
      rw [hw, transport_diag, ht]
    · have hw : transport σ W = W * swapMatrix m := by
        unfold W
        rw [transport_wing, ← wing_neg]
        congr
      have ht : Units.map σ.toMonoidHom t = t⁻¹ := by
        apply Units.ext
        change σ ((1 + r) / (1 - r)) = _
        simp [t, h, sub_eq_add_neg]
      unfold X
      rw [hw, transport_diag, ht, mul_assoc W (swapMatrix m), swap_inv]
      group
  obtain ⟨g, hg⟩ := fixed _ hinv
  obtain ⟨z, hz⟩ := point_of_read (m := m) hr X (diag_so _ _ _) g (by
    change bc K g * W = W * X
    rw [hg, inv_mul_cancel_right])
  refine ⟨t, z, ?_, ?_, hz.trans (diag_val _ _ _)⟩
  · intro h
    have he := (div_eq_iff hn).mp (show (1 + r) / (1 - r) = 1 from h)
    apply hr0
    linear_combination he / 2
  · intro h
    have he := (div_eq_iff hn).mp (show (1 + r) / (1 - r) = -1 from h)
    apply one_ne_zero (α := K)
    linear_combination he / 2

/-- A rational point acting by reciprocal scalars distinct from one another
on the chosen pair of lines and by the identity elsewhere. -/
private theorem on_axis [IsGalois F K] (hr : r ^ 2 = algebraMap F K d.val)
    (i : Fin (m+1)) :
    ∃ (t : Kˣ) (z : points m d), t.val ≠ 1 ∧ t.val ≠ -1 ∧
      (frame m d r hr).read z = torus .even K (axis i) t := by
  by_cases e : ¬IsSquare d.val ∧ i = Fin.last m
  · rw [e.2]; exact nonsplit hr e.1
  have hx (h : ¬IsSquare d.val) : (swapLast _).act (axis i) = axis i :=
    (swap_fix _).mpr (Pi.single_eq_of_ne (fun h' => e ⟨h, h'.symm⟩) _)
  obtain ⟨z, hz⟩ := diag_point hr (axis i) hx (two F)
  rw [map_two] at hz
  exact ⟨two K, z, by norm_num [two], by norm_num [two], hz⟩

omit [CharZero K] in
private theorem weights (i : Fin n) (t : Kˣ) (h₁ : t.val ≠ 1) (h₂ : t.val ≠ -1)
    (b : Bool) (j : I n) (h : loc (i,b) ≠ j) :
    t.val ^ exponent .even (axis i) (loc (i,b)) ≠ t.val ^ exponent .even (axis i) j := by
  have h₃ : t.val ≠ t.val⁻¹ := by
    intro e
    have es : t.val ^ 2 = 1 := by
      rw [sq]
      exact (congrArg (fun a => t.val * a) e).trans (mul_inv_cancel₀ t.ne_zero)
    exact (sq_eq_one_iff.mp es).elim h₁ h₂
  have h₄ : t.val⁻¹ ≠ 1 := by simpa using h₁
  obtain ⟨⟨k,c⟩, rfl⟩ := (pairsEquiv n).surjective j
  change loc (i,b) ≠ loc (k,c) at h
  change _ ≠ t.val ^ exponent .even (axis i) (loc (k,c))
  by_cases e : k = i
  · subst k
    cases b <;> cases c <;>
      simp [loc, exponent_left, exponent_rev_left .even (by decide), axis, h₃, h₃.symm] at h ⊢
  · cases b <;> cases c <;>
      simp [loc, exponent_left, exponent_rev_left .even (by decide), axis,
        Pi.single_eq_of_ne e, h₁, h₄]

omit [CharZero F] in
private theorem read_comm (hr : r ^ 2 = algebraMap F K d.val)
    {g h : MatGL (m+1) F} (e : Commute g h) :
    Commute (readGL hr g).val (readGL hr h).val := by
  have he : Commute (readGL hr g) (readGL hr h) := by
    rw [Commute, SemiconjBy, readGL, readGL]
    simp only [mul_assoc, mul_inv_cancel_left]
    rw [← mul_assoc (bc K g), (e.map (bc K)).eq, mul_assoc]
  exact congrArg Units.val he.eq

private theorem form (hr : r ^ 2 = algebraMap F K d.val) (g : fullPoints m d) :
    (readGL hr g.val).valᵀ * (splitGram m).val * (readGL hr g.val).val =
      (splitGram m).val := by
  let W := splitting m d r hr
  let X := bc K g.val
  let A := (bc K (gramUnit m d)).val
  let Y := readGL hr g.val
  have hw : W.valᵀ * A * W.val = (splitGram m).val := by
    unfold A
    rw [bc_gram]
    exact wingBasis_transpose_mul_mul (root_ne_zero hr) hr
  have hx : W.val * Y.val = X.val * W.val := by
    exact congrArg Units.val (show W * Y = X * W by
      change W * (W⁻¹ * X * W) = X * W
      group)
  have hg : g.val.valᵀ * (gramUnit m d).val * g.val.val = (gramUnit m d).val := by
    simpa [fullPoints, UnitaryGroup.mem_ofForm_iff] using g.property
  have hform : X.valᵀ * A * X.val = A := by
    have h := congrArg (algebraMap F K).mapMatrix hg
    rw [map_mul, map_mul] at h
    exact h
  change Y.valᵀ * _ * Y.val = _
  rw [← hw]
  calc
    _ = (W.val * Y.val)ᵀ * A * (W.val * Y.val) := by
      rw [Matrix.transpose_mul]; simp only [mul_assoc]
    _ = W.valᵀ * (X.valᵀ * A * X.val) * W.val := by
      rw [hx, Matrix.transpose_mul]; simp only [mul_assoc]
    _ = _ := by rw [hform]

omit [CharZero K] in
private theorem det_split (X : Matrix (EvenOrthogonal.MatrixModel.Coord m)
    (EvenOrthogonal.MatrixModel.Coord m) K)
    (h : Xᵀ * (splitGram m : MatGL (m+1) K).val * X = (splitGram m).val)
    (off : ∀ i j, i ≠ j → X i j = 0) : X.det = 1 := by
  let a := fun i => X i i
  have hd : X = Matrix.diagonal a := by
    ext i j
    by_cases e : i = j
    · subst j; exact (Matrix.diagonal_apply_eq a i).symm
    · rw [off i j e, Matrix.diagonal_apply_ne _ e]
  rw [hd, Matrix.det_diagonal]
  change ∏ i : I (m+1), a i = 1
  rw [← Equiv.prod_comp (pairsEquiv (m+1)) (fun i : I (m+1) => a i), Fintype.prod_prod_type]
  rw [hd, Matrix.diagonal_transpose] at h
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.prod_bool]
  let j : EvenOrthogonal.MatrixModel.Coord m := left .even i
  have he := congrFun (congrFun h j.rev) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, splitGram, monomial_apply] at he
  change a j.rev * a j = 1
  simpa using he

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {d : F.Carrierˣ}
  [Algebra F.Carrier K]

attribute [local instance] SplitBC.padic_charZero

private theorem orient [IsGalois F.Carrier K] (hr : r ^ 2 = algebraMap F.Carrier K d.val)
    (s : EvenOrthogonal.StandardFlag m d) (g : fullPoints m d)
    (hc : ∀ z : (standardParabolic F s).M, Commute g.val z.val.val) :
    g ∈ special m d := by
  let Y := readGL hr g.val
  have hd : Y.val.det = 1 := by
    apply det_split _ (form hr g)
    intro i j hij
    obtain ⟨⟨k,b⟩, hi⟩ := (pairsEquiv (m+1)).surjective (show I (m+1) from i)
    obtain ⟨t,z,h₁,h₂,hz⟩ := on_axis hr k
    have hzM : z ∈ (standardParabolic F s).M := by
      rw [Geometry.mem_iff F hr, hz, torus]
      exact fun a b h => Matrix.diagonal_apply_ne _ (by rintro rfl; exact h rfl)
    let X : Square .even (m+1) K := Y.val
    have e : X * (frame m d r hr).read z = (frame m d r hr).read z * X :=
      (read_comm hr (hc ⟨z,hzM⟩)).eq
    rw [hz, torus] at e
    have h := congrFun (congrFun e (show I (m+1) from i)) (show I (m+1) from j)
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h
    by_contra hn
    have hne := weights k t h₁ h₂ b j (fun he => hij (hi.symm.trans he))
    exact hne ((congrArg (fun a => t.val ^ exponent .even (axis k) a) hi).trans
      (mul_right_cancel₀ hn h.symm))
  rw [Even.mem_special_iff]
  apply (algebraMap F.Carrier K).injective
  rw [map_one, RingHom.map_det]
  change (bc K g.val).val.det = 1
  let W := splitting m d r hr
  have h : bc K g.val * W = W * Y := by
    change bc K g.val * W = W * (W⁻¹ * bc K g.val * W)
    group
  have e := congrArg (fun x : MatGL (m+1) K => x.val.det) h
  simp only [Units.val_mul, Matrix.det_mul, hd, mul_one] at e
  exact mul_right_cancel₀ (Matrix.GeneralLinearGroup.det W).ne_zero (e.trans (one_mul _).symm)

end LeviTorus

attribute [local instance] SplitBC.padic_charZero

/-- Every full isometry centralizing the connected standard Levi has determinant one. -/
theorem evenCentralizer : EvenCentralizerStatement.{u} := by
  intro p hp F m d s g hc
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap F.Carrier (AlgebraicClosure F.Carrier) d.val) (show 0 < 2 by decide)
  exact LeviTorus.orient F hr s g hc

end Langlands.Endoscopy.Tempered
