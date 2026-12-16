import Langlands.Endoscopy.Real.RealEllipticOrbitStatement
import Langlands.Endoscopy.Real.RealEllipticComplexificationProof

/-! # Conjugacy of twisted elements in signed elliptic charts -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m} {e : Chart d s} {f : Chart d t}
  {E : ComplexChart e} {F : ComplexChart f} {a b : Points m} {w : SignedOrder m}

namespace SignedOrder

/-- Pull the target pairs back to the source order, exchanging the marked axes. -/
private def pull (w : SignedOrder m) : Pairs m ≃ₗ[ℂ] Pairs m :=
  let p := Equiv.optionCongr w.1
  let flip (i : Half m) (z : ℂ × ℂ) := if i.elim false w.2 then z.swap else z
  { toFun x i := flip i (x (p i))
    invFun x i := flip (p.symm i) (x (p.symm i))
    left_inv x := by funext i; simp only [p.apply_symm_apply, flip]; split <;> rfl
    right_inv x := by funext i; simp only [p.symm_apply_apply, flip]; split <;> rfl
    map_add' x y := by funext i; dsimp only [Pi.add_apply, flip]; split <;> rfl
    map_smul' c x := by funext i; dsimp only [Pi.smul_apply, flip]; split <;> rfl }

private theorem cross_pull (w : SignedOrder m) (x y : Pairs m) :
    cross (pull w x) (pull w y) = cross x y := by
  unfold cross
  conv_rhs => rw [← Equiv.sum_comp (Equiv.optionCongr w.1)]
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | none => rfl
  | some i =>
    cases h : w.2 i
    · simp [pull, h]
    · simp [pull, h, add_comm]

private theorem descent_pull (hs : s = pullSigns w t) (x : Pairs m) :
    pull w (descent t x) = descent s (pull w x) := by
  subst s
  funext i
  cases i with
  | none => rfl
  | some i => cases h : w.2 i <;> simp [descent, pull, h, ellipticSigns, pullSigns]

private theorem pull_twist (hw : Matches w a b) (h : a none = b none) (x : Pairs m) :
    pull w (scale b (lastSwap m x)) = scale a (lastSwap m (pull w x)) := by
  funext i
  cases i with
  | none =>
    change pairScale (b none) (x none).swap = pairScale (a none) (x none).swap
    rw [h]
  | some i =>
    cases hbit : w.2 i <;>
      simp [pull, scale, lastSwap, pairScale, hw i, oriented, hbit]

private def changeChart (E : ComplexChart e) (F : ComplexChart f) (w : SignedOrder m) :
    full m (complexUnit d) :=
  ⟨F.coord.trans ((pull w).trans E.coord.symm), by
    intro x y
    change pairing _ _ (E.coord.symm (pull w (F.coord x)))
      (E.coord.symm (pull w (F.coord y))) = pairing _ _ x y
    rw [← E.isometry, E.coord.apply_symm_apply, E.coord.apply_symm_apply, cross_pull, F.isometry]⟩

private theorem change_apply (x : Space m ℂ) :
    E.coord ((changeChart E F w).val x) = pull w (F.coord x) := E.coord.apply_symm_apply _

private theorem change_twist (E : ComplexChart e) (F : ComplexChart f)
    (hw : Matches w a b) (h : a none = b none) :
    changeChart E F w * F.twisted b = E.twisted a * changeChart E F w := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply E.coord.injective
  change E.coord ((changeChart E F w).val ((F.rotate b).val (F.mirror.val x))) =
    E.coord ((E.rotate a).val (E.mirror.val ((changeChart E F w).val x)))
  rw [change_apply, F.rotate_apply, F.mirror_apply, E.rotate_apply, E.mirror_apply,
    change_apply, pull_twist hw h]

/-- Correct only the discrepancy at the last, reflected plane. -/
private theorem corrected_twist (E : ComplexChart e) (F : ComplexChart f)
    (hw : Matches w a b) {r : Points m} (hr : r none * r none = a none / b none) :
    E.rotate r * changeChart E F w * F.twisted b =
      E.twisted a * (E.rotate r * changeChart E F w) := by
  have hw' : Matches w (a / (r / theta m r)) b := by
    intro i
    change a (some i) / (r (some i) / r (some i)) = _
    rw [div_self', div_one, hw i]
  have h : (a / (r / theta m r)) none = b none := by
    change a none / (r none / (r none)⁻¹) = b none
    rw [div_inv_eq_mul, hr, div_div_cancel]
  rw [mul_assoc, change_twist E F hw' h, ← mul_assoc, E.rotate_twisted, mul_assoc]

private theorem corrected_real (E : ComplexChart e) (F : ComplexChart f)
    (hs : s = pullSigns w t) (r : CompactElliptic m) (x : Space m ℂ) :
    star ((E.rotate (includeCircle m r) * changeChart E F w).val x) =
      (E.rotate (includeCircle m r) * changeChart E F w).val (star x) := by
  change star ((E.rotate (includeCircle m r)).val ((changeChart E F w).val x)) =
    (E.rotate (includeCircle m r)).val ((changeChart E F w).val (star x))
  rw [E.rotate_conjugation, sigma_includeCircle]
  apply congrArg (E.rotate (includeCircle m r)).val
  apply E.coord.injective
  rw [E.conjugation, change_apply, change_apply, F.conjugation, descent_pull hs]

end SignedOrder

private theorem realVector_inj : Function.Injective (realVector (m := m)) := by
  intro x y h
  exact funext fun i => Complex.ofReal_injective (congrFun h i)

/-- Restrict an isometry commuting with complex conjugation to its real points. -/
private theorem restrict_isometry (G : full m (complexUnit d))
    (hG : ∀ x, star (G.val x) = G.val (star x)) :
    ∃ g : full m d, ∀ x, G.val (realVector x) = realVector (g.val x) := by
  let A : Space m ℝ →ₗ[ℝ] Space m ℝ :=
    { toFun x i := (G.val (realVector x) i).re
      map_add' x y := by
        have ha : realVector (x + y) = realVector x + realVector y := by
          funext i; simp [realVector]
        funext i
        rw [ha, map_add, Pi.add_apply, Complex.add_re]
        rfl
      map_smul' c x := by
        have hc : realVector (c • x) = (c : ℂ) • realVector x := by
          funext i; simp [realVector]
        funext i
        rw [hc, map_smul, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
        rfl }
  have hA (x : Space m ℝ) : G.val (realVector x) = realVector (A x) := by
    have hc : star (realVector x) = realVector x := by funext i; simp [realVector]
    have hg := hG (realVector x)
    rw [hc] at hg
    funext i
    exact (Complex.conj_eq_iff_re.mp (congrFun hg i)).symm
  have hinj : Function.Injective A := by
    intro x y h
    apply realVector_inj
    apply G.val.injective
    rw [hA, hA, h]
  refine ⟨⟨LinearEquiv.ofBijective A ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩, ?_⟩, hA⟩
  intro x y
  change pairing m d (A x) (A y) = pairing m d x y
  apply Complex.ofReal_injective
  have hp (u v : Space m ℝ) : Complex.ofReal (pairing m d u v) =
      pairing m (complexUnit d) (realVector u) (realVector v) := by
    simp [pairing, complexUnit, realVector]
  rw [hp, hp, ← hA, ← hA]
  exact G.property _ _

private theorem so_of_reverse {K : Type*} [Field K] [CharZero K] {D : Kˣ}
    {x y g : full m D} (hx : det m D x = -1) (hg : g * y = x * g) : SOConjugate x y := by
  apply (soConjugate_iff hx).mpr
  exact ⟨g⁻¹, by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hg, mul_inv_cancel_right]⟩

private theorem complex_match (E : ComplexChart e) (F : ComplexChart f)
    (hw : SignedOrder.Matches w a b) : SOConjugate (E.twisted a) (F.twisted b) := by
  obtain ⟨z, hz⟩ := CompactBinary.complex_square (a none / b none)
  exact so_of_reverse (E.det_twisted a) (SignedOrder.corrected_twist E F hw
    (r := fun i => i.elim z (fun _ => 1)) hz)

variable {u v : CompactElliptic m} {δ γ : full m d}

private theorem real_match (hδ : E.Realizes δ u) (hγ : F.Realizes γ v)
    (hw : SignedOrder.Matches w (includeCircle m u) (includeCircle m v))
    (hs : s = SignedOrder.pullSigns w t) : SOConjugate δ γ := by
  obtain ⟨z, hz⟩ := CompactBinary.circle_square_surjective (u none / v none)
  change z ^ 2 = u none / v none at hz
  let r : CompactElliptic m := fun i => i.elim z (fun _ => 1)
  have hr : includeCircle m r none * includeCircle m r none =
      includeCircle m u none / includeCircle m v none := by
    change Circle.toUnits z * Circle.toUnits z = Circle.toUnits (u none) / Circle.toUnits (v none)
    rw [← sq, ← map_pow, hz, map_div]
  let G := E.rotate (includeCircle m r) * SignedOrder.changeChart E F w
  obtain ⟨g, hg⟩ := restrict_isometry G (SignedOrder.corrected_real E F hs r)
  apply so_of_reverse (g := g) (E.det_realizes hδ)
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply realVector_inj
  change realVector (g.val (γ.val x)) = realVector (δ.val (g.val x))
  rw [← hg, ← hγ, ← hδ, ← hg]
  exact congrArg (fun k : full m (complexUnit d) => k.val (realVector x))
    (SignedOrder.corrected_twist E F hw hr)

/-- The transition to the chart transported by `g` extends `g` complex linearly. -/
private theorem extend_intertwiner (hδ : E.Realizes δ u) (hγ : F.Realizes γ v)
    {g : full m d} (hg : g * δ = γ * g) :
    ∃ G : full m (complexUnit d), G * E.twisted (includeCircle m u) =
      F.twisted (includeCircle m v) * G ∧ ∀ x, star (G.val x) = G.val (star x) := by
  obtain ⟨C⟩ := realEllipticComplexification m d s (e.conjugate g)
  let G := E.transition C
  have hG (x : Space m ℝ) : G.val (realVector x) = realVector (g.val x) := by
    simpa only [Chart.conjugate_transport] using E.transition_real C rfl x
  refine ⟨G, ?_, ?_⟩
  · apply Subtype.ext
    apply real_ext
    intro x
    change G.val ((E.twisted (includeCircle m u)).val (realVector x)) =
      (F.twisted (includeCircle m v)).val (G.val (realVector x))
    rw [hδ, hG, hG, hγ]
    exact congrArg (fun k : full m d => realVector (k.val x)) hg
  · intro x
    apply C.coord.injective
    unfold G
    rw [C.conjugation, E.transition_apply, E.transition_apply, E.conjugation]

/-- The two eigen-coordinates of a plane lie over the same index, including
on the last plane where the coordinates are the two reflection eigenlines. -/
private def plane : Index m → Half m := Sum.elim id id

private theorem pair_zero (a : Points m) (z : Space m ℂ) (i : Half m)
    (hl : z (.inl i) = 0) (hr : z (.inr i) = 0) : (eigenBasis a).symm z i = 0 := by
  cases i <;> simp [eigenBasis, hl, hr]

private theorem eigen_support (ha : Function.Injective (eigenvalues a)) {j : Index m}
    {x : Space m ℂ} (hx : (E.twisted a).val x = eigenvalues a j • x)
    (i : Half m) (hi : i ≠ plane j) : E.coord x i = 0 := by
  have hzero (k : Index m) (hk : plane k = i) : eigenBasis a (E.coord x) k = 0 := by
    have he := E.twisted_eigenvalues a x k
    rw [hx, map_smul, map_smul, Pi.smul_apply, smul_eq_mul] at he
    by_contra hn
    exact hi (hk.symm.trans (congrArg plane (ha (mul_right_cancel₀ hn he)).symm))
  rw [← (eigenBasis a).symm_apply_apply (E.coord x)]
  exact pair_zero a _ i (hzero _ rfl) (hzero _ rfl)

private theorem pair_length (s : PairSigns m) (i : Half m) (y : Pairs m)
    (hy : y ≠ 0) (hsupp : ∀ k, k ≠ i → y k = 0) :
    ∃ r : ℝ, 0 < r ∧ (cross y (descent s y)).re = ((s i : ℤ) : ℝ) * r := by
  have hn : y i ≠ 0 := by
    intro hz
    apply hy
    funext k
    by_cases h : k = i
    · exact h ▸ hz
    · exact hsupp k h
  refine ⟨Complex.normSq (y i).1 + Complex.normSq (y i).2, ?_, ?_⟩
  · by_cases h : (y i).1 = 0
    · have h' : (y i).2 ≠ 0 := fun he => hn (Prod.ext h he)
      exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h')
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
  rw [cross, Finset.sum_eq_single i]
  · change ((y i).1 * (((s i : ℤ) : ℂ) * star (y i).1) +
      (y i).2 * (((s i : ℤ) : ℂ) * star (y i).2)).re = _
    rw [mul_left_comm, mul_left_comm (y i).2, ← mul_add, Complex.star_def,
      Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ← Complex.ofReal_intCast,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro k _ hk
    simp [hsupp k hk]
  · simp

/-- The sign of the Hermitian length of a nonzero eigenvector is the plane sign. -/
private theorem eigen_sign (ha : Function.Injective (eigenvalues a)) {j : Index m}
    {x : Space m ℂ} (hn : x ≠ 0) (hx : (E.twisted a).val x = eigenvalues a j • x) :
    ∃ r : ℝ, 0 < r ∧ (pairing m (complexUnit d) x (star x)).re =
      ((s (plane j) : ℤ) : ℝ) * r := by
  rw [← E.isometry, E.conjugation]
  exact pair_length _ _ _ (fun h => hn (E.coord.map_eq_zero_iff.mp h)) (eigen_support ha hx)

private theorem sign_eq {c₁ c₂ : ℤˣ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (he : ((c₁ : ℤ) : ℝ) * p = ((c₂ : ℤ) : ℝ) * q) : c₁ = c₂ := by
  rcases Int.units_eq_one_or c₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or c₂ with rfl | rfl <;>
    norm_num at he ⊢ <;> linarith

private theorem sign_of_equal_eigenvalue {G : full m (complexUnit d)}
    (hg : G * E.twisted a = F.twisted b * G) (hc : ∀ x, star (G.val x) = G.val (star x))
    (ha : Function.Injective (eigenvalues a)) (hb : Function.Injective (eigenvalues b))
    {i j : Index m} (he : eigenvalues a i = eigenvalues b j) : s (plane i) = t (plane j) := by
  let A := E.coord.trans (eigenBasis a)
  let x := A.symm (Pi.single i 1)
  have hx : A x = Pi.single i 1 := A.apply_symm_apply _
  have hn : x ≠ 0 := by
    intro hz
    have hi := congrFun hx i
    simp [hz] at hi
  have hv : (E.twisted a).val x = eigenvalues a i • x := by
    apply A.injective
    rw [map_smul, hx]
    funext k
    change eigenBasis a (E.coord ((E.twisted a).val x)) k = _
    rw [E.twisted_eigenvalues, show eigenBasis a (E.coord x) = _ from hx]
    by_cases h : k = i <;> simp [h]
  have hv' : (F.twisted b).val (G.val x) = eigenvalues b j • G.val x := by
    have h : (F.twisted b).val (G.val x) = G.val ((E.twisted a).val x) :=
      congrArg (fun z : full m (complexUnit d) => z.val x) hg.symm
    rw [h, hv, map_smul, he]
  obtain ⟨p, hp, h₁⟩ := eigen_sign ha hn hv
  obtain ⟨q, hq, h₂⟩ := eigen_sign hb (fun h => hn (G.val.map_eq_zero_iff.mp h)) hv'
  apply sign_eq hp hq
  rw [← h₁, ← h₂, hc]
  exact congrArg Complex.re (G.property x (star x)).symm

private theorem signs_of_intertwiner {G : full m (complexUnit d)}
    (hg : G * E.twisted a = F.twisted b * G) (hc : ∀ x, star (G.val x) = G.val (star x))
    (ha : Function.Injective (eigenvalues a)) (hw : SignedOrder.Matches w a b) :
    s = SignedOrder.pullSigns w t := by
  have hs {i j : Index m} (he : eigenvalues a i = eigenvalues b j) :=
    sign_of_equal_eigenvalue hg hc ha (hw.simple ha) he
  funext i
  cases i with
  | none => exact hs (i := .inl none) (j := .inl none) rfl
  | some i =>
    have he : eigenvalues a (.inl (some i)) = eigenvalues b (SignedOrder.axis (w.1 i) (w.2 i)) := by
      rw [SignedOrder.axis_value, eigenvalues, hw i]
    have h := hs he
    cases hbit : w.2 i <;> simpa [SignedOrder.axis, hbit, SignedOrder.pullSigns, plane] using h

end EllipticPlanes

/-- Signed matching suffices over the complex numbers. On the simple locus,
real conjugacy is equivalent to signed matching preserving the plane signs. -/
theorem realEllipticOrbit : RealEllipticOrbitStatement := by
  intro m d s t e f E F
  refine ⟨fun _ _ _ hw => complex_match E F hw, ?_⟩
  intro u v δ γ hδ hγ hu
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨G, hG, hc⟩ := extend_intertwiner hδ hγ hg
    obtain ⟨w, hw⟩ := SignedOrder.of_spectrum hu (ComplexChart.spectrum_of_intertwiner hG)
    exact ⟨w, hw, signs_of_intertwiner hG hc hu hw⟩
  · rintro ⟨w, hw, hs⟩
    exact real_match hδ hγ hw hs

end Langlands.Endoscopy.Real
