import Langlands.Endoscopy.Real.RealEllipticWeylStatement

/-! # Descent of fixed Weyl classes in elliptic charts -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m}

/-- Agreement of the real and complex actions on real vectors. -/
def ExtendsReal (g : full m (complexUnit d)) (n : full m d) : Prop :=
  ∀ x : Space m ℝ, g.val (realVector x) = realVector (n.val x)

theorem realVector_injective : Function.Injective (realVector (m := m)) :=
  fun _ _ h => funext fun i => Complex.ofReal_injective (congrFun h i)

theorem star_realVector (x : Space m ℝ) : star (realVector x) = realVector x := by
  funext i
  simp [realVector]

theorem realVector_re {x : Space m ℂ} (h : star x = x) :
    realVector (fun i => (x i).re) = x := by
  funext i
  have hi := congrArg Complex.im (congrFun h i)
  change (star (x i)).im = (x i).im at hi
  rw [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · rw [realVector, Complex.ofReal_im]
    linarith

theorem pairing_realVector (x y : Space m ℝ) :
    pairing m (complexUnit d) (realVector x) (realVector y) = Complex.ofReal (pairing m d x y) := by
  simp [pairing, realVector, complexUnit]

variable {g k : full m (complexUnit d)} {n l : full m d}

theorem ExtendsReal.mul (h : ExtendsReal g n) (h' : ExtendsReal k l) :
    ExtendsReal (g * k) (n * l) := by
  intro x
  change g.val (k.val (realVector x)) = realVector (n.val (l.val x))
  rw [h', h]

theorem ExtendsReal.unique (h : ExtendsReal g n) (h' : ExtendsReal g l) : n = l := by
  apply Subtype.ext
  exact LinearEquiv.ext fun x => realVector_injective ((h x).symm.trans (h' x))

theorem ExtendsReal.det_eq (h : ExtendsReal g n) :
    (det m (complexUnit d) g).val = (↑(det m d n).val : ℂ) := by
  have hm : matrix g = (matrix n).map (algebraMap ℝ ℂ) := by
    ext i j
    rw [matrix, Matrix.map_apply, matrix, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    have hj : (Pi.single j 1 : Space m ℂ) = realVector (Pi.single j 1) := by
      funext k
      by_cases hk : k = j <;> simp [realVector, hk]
    rw [hj]
    exact congrFun (h (Pi.single j 1)) i
  rw [← matrix_det, hm, ← matrix_det]
  exact ((algebraMap ℝ ℂ).map_det (matrix n)).symm

theorem ExtendsReal.special_iff (h : ExtendsReal g n) :
    g ∈ special m (complexUnit d) ↔ n ∈ special m d := by
  change det m _ g = 1 ↔ det m _ n = 1
  rw [← Units.val_inj, h.det_eq, ← Units.val_inj, Units.val_one, Units.val_one,
    Complex.ofReal_eq_one]

theorem ExtendsReal.conjugation (h : ExtendsReal g n) (x : Space m ℂ) :
    star (g.val x) = g.val (star x) := by
  have hx : x = realVector (fun i => (x i).re) + Complex.I • realVector (fun i => (x i).im) := by
    funext i
    change x i = ↑(x i).re + Complex.I * ↑(x i).im
    rw [mul_comm, Complex.re_add_im]
  rw [hx, map_add, map_smul, h, h, star_add, star_smul, star_realVector, star_realVector,
    star_add, star_smul, star_realVector, star_realVector, map_add, map_smul, h, h]

/-- Descent on the full orthogonal group by restriction to conjugation-fixed vectors. -/
theorem extendsReal_iff : (∃ n, ExtendsReal g n) ↔ ∀ x, star (g.val x) = g.val (star x) := by
  constructor
  · rintro ⟨n, hn⟩
    exact hn.conjugation
  intro hg
  let A : Space m ℝ → Space m ℝ := fun x i => (g.val (realVector x) i).re
  have hA (x) : realVector (A x) = g.val (realVector x) :=
    realVector_re (by rw [hg, star_realVector])
  have bij : Function.Bijective A := by
    constructor
    · intro x y h
      apply realVector_injective
      apply g.val.injective
      rw [← hA, ← hA, h]
    · intro y
      obtain ⟨x, hx⟩ := g.val.surjective (realVector y)
      have h : star x = x := g.val.injective (by rw [← hg, hx, star_realVector])
      refine ⟨fun i => (x i).re, realVector_injective ?_⟩
      rw [hA, realVector_re h, hx]
  let L : Space m ℝ →ₗ[ℝ] Space m ℝ :=
    { toFun := A
      map_add' := by
        intro x y
        apply realVector_injective
        have hr : realVector (x + y) = realVector x + realVector y := by
          funext i; simp [realVector]
        rw [hA, hr, map_add, ← hA, ← hA]
        funext i; simp [realVector]
      map_smul' := by
        intro c x
        apply realVector_injective
        have hr : realVector (c • x) = (c : ℂ) • realVector x := by
          funext i; simp [realVector]
        rw [hA, hr, map_smul, ← hA]
        funext i; simp [realVector] }
  refine ⟨⟨LinearEquiv.ofBijective L bij, ?_⟩, fun x => (hA x).symm⟩
  intro x y
  change pairing m d (A x) (A y) = pairing m d x y
  apply Complex.ofReal_injective
  rw [← pairing_realVector, ← pairing_realVector, hA, hA]
  exact g.property _ _

theorem sigma_fixed_iff (a : Points m) : sigma m a = a ↔ ∃ u, includeCircle m u = a := by
  constructor
  · intro h
    have hn (i) : ‖(a i : ℂ)‖ = 1 := by
      have he : a i = (star (a i))⁻¹ := (congrFun h i).symm
      have e := congrArg Units.val (eq_inv_iff_mul_eq_one.mp he)
      rw [Units.val_mul, Units.coe_star, Complex.star_def, Complex.mul_conj, Units.val_one,
        Complex.ofReal_eq_one] at e
      rw [Complex.norm_def, e, Real.sqrt_one]
    exact ⟨fun i => ⟨a i, mem_sphere_zero_iff_norm.mpr (hn i)⟩, funext fun _ => Units.ext rfl⟩
  · rintro ⟨u, rfl⟩
    exact sigma_includeCircle u

theorem SignedOrder.pullCircle_surjective (w : SignedOrder m) :
    Function.Surjective w.pullCircle := by
  intro u
  refine ⟨fun i => if w.flip (w.index.symm i) then (u (w.index.symm i))⁻¹ else u (w.index.symm i), ?_⟩
  funext i
  simp only [pullCircle, Equiv.symm_apply_apply]
  cases w.flip i <;> simp

theorem ExtendsReal.eq (h : ExtendsReal g n) (h' : ExtendsReal k n) : g = k :=
  Subtype.ext (real_ext fun x => (h x).trans (h' x).symm)

namespace ComplexChart

variable {e : Chart d s} (E : ComplexChart e) (w : SignedOrder m)

theorem lift_cocycle : E.HasCocycle (E.lift w) (ellipticSigns m (w.pullSigns s / s)) := by
  have he : E.transition E = 1 := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact E.coord.injective (E.transition_apply E x)
  simpa only [he, one_mul] using E.transition_lift_cocycle E w

/-- A torus correction cannot erase the sign obstruction to a real representative. -/
theorem lift_real_iff (a : Points m) :
    (∃ n, ExtendsReal (E.lift w * E.rotate a) n) ↔
      w.pullSigns s = s ∧ ∃ u, includeCircle m u = a := by
  rw [extendsReal_iff, ← sigma_fixed_iff]
  have hc := E.cocycle_mul (E.lift_cocycle w) a
  constructor
  · intro h
    have h1 : E.HasCocycle (E.lift w * E.rotate a) 1 := by
      intro x
      rw [map_one]
      exact h x
    have hz := E.cocycle_unique hc h1
    rw [← mul_div_assoc, div_eq_one] at hz
    replace hz := congrArg (· / sigma m a) hz
    rw [mul_div_cancel_right] at hz
    have hs : w.pullSigns s / s = 1 := by
      funext i
      have hp := boundary_pos a i
      change 0 < (↑((a / sigma m a) i) : ℂ).re at hp
      rw [← hz] at hp
      change 0 < ((((w.pullSigns s / s) i : ℤˣ) : ℤ) : ℂ).re at hp
      rcases Int.units_eq_one_or ((w.pullSigns s / s) i) with hi | hi
      · exact hi
      · norm_num [hi] at hp
    rw [hs, map_one, eq_comm, div_eq_one] at hz
    exact ⟨div_eq_one.mp hs, hz.symm⟩
  · rintro ⟨hs, ha⟩
    rw [hs, div_self', map_one, ha, div_self', one_mul] at hc
    intro x
    specialize hc x
    rw [map_one] at hc
    exact hc

/-- Real representatives of the indicated signed order, with arbitrary compact correction. -/
def HasOrder (n : full m d) (w : SignedOrder m) : Prop :=
  ∃ u, ExtendsReal (E.lift w * E.rotate (includeCircle m u)) n

theorem order_signs {w : SignedOrder m} (hn : E.HasOrder n w) : w.pullSigns s = s := by
  obtain ⟨u, hu⟩ := hn
  exact ((E.lift_real_iff w _).mp ⟨n, hu⟩).1

theorem order_iff (hw : RealEllipticWeylStatement) :
    (∃ n : special m d, E.HasOrder n.val w) ↔ w.pullSigns s = s := by
  constructor
  · rintro ⟨n, hn⟩
    exact E.order_signs hn
  intro hs
  obtain ⟨n, hn⟩ := (E.lift_real_iff w _).mpr ⟨hs, 1, rfl⟩
  have hsp := hn.special_iff.mp ((special m _).mul_mem ((hw m d s e E).1 w) (E.rotate_special _))
  exact ⟨⟨n, hsp⟩, 1, hn⟩

theorem order_mul_iff (u : CompactElliptic m) : E.HasOrder (n * e.rotate u) w ↔ E.HasOrder n w := by
  have h {g : full m d} (v : CompactElliptic m) (hg : E.HasOrder g w) :
      E.HasOrder (g * e.rotate v) w := by
    obtain ⟨a, ha⟩ := hg
    refine ⟨a * v, ?_⟩
    rw [map_mul, map_mul, ← mul_assoc]
    exact ha.mul (E.rotate_real v)
  constructor
  · intro hn
    simpa using h u⁻¹ hn
  exact h u

theorem order_coset {w : SignedOrder m} (hn : E.HasOrder n w) :
    E.HasOrder l w ↔ ∃ v, l = n * e.rotate v := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := hn
    refine ⟨a⁻¹ * b, hb.unique ?_⟩
    have h := ha.mul (E.rotate_real (a⁻¹ * b))
    rw [map_mul, map_inv, map_mul, map_inv, mul_assoc, mul_inv_cancel_left] at h
    exact h
  · rintro ⟨v, rfl⟩
    exact (E.order_mul_iff w v).mpr hn

theorem order_rotate {w : SignedOrder m} (hn : E.HasOrder n w) (u : CompactElliptic m) :
    n * e.rotate (w.pullCircle u) = e.rotate u * n := by
  obtain ⟨a, ha⟩ := hn
  have h := ha.mul (E.rotate_real (w.pullCircle u))
  rw [← w.pull_includeCircle, mul_assoc, ← map_mul, mul_comm (includeCircle m a), map_mul,
    ← mul_assoc, lift_rotate, mul_assoc] at h
  exact h.unique ((show ExtendsReal _ _ from E.rotate_real u).mul ha)

end ComplexChart

/-- The class in the compact normalizer modulo compact rotations is fixed by `δ`. -/
def Chart.FixedReal (e : Chart d s) (δ n : full m d) : Prop :=
  n ∈ Subgroup.normalizer e.rotate.range ∧ ∃ v, δ * n = n * (e.rotate v * δ)

namespace ComplexChart

variable {e : Chart d s} (E : ComplexChart e) {w : SignedOrder m}
    {δ : full m d} {u : CompactElliptic m}

theorem realizes_mul (hδ : E.Realizes δ u) (v : CompactElliptic m) :
    E.Realizes (e.rotate v * δ) (v * u) := by
  rw [Realizes, map_mul]
  change ExtendsReal (E.twisted _) _
  rw [twisted, map_mul, mul_assoc]
  exact (show ExtendsReal _ _ from E.rotate_real v).mul hδ

theorem fixedReal_of_order (hδ : E.Realizes δ u) (hn : E.HasOrder n w) : e.FixedReal δ n := by
  constructor
  · intro g
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := w.pullCircle_surjective a
      exact ⟨b, by rw [E.order_rotate hn, mul_inv_cancel_right]⟩
    · rintro ⟨b, hb⟩
      refine ⟨w.pullCircle b, ?_⟩
      apply mul_left_cancel (a := n)
      rw [E.order_rotate hn, hb, inv_mul_cancel_right]
  obtain ⟨a, ha⟩ := hn
  let v := w.pullCircle u / (a / compactReflection m a)
  have hv : includeCircle m v = w.pull (includeCircle m u) /
      (includeCircle m a / theta m (includeCircle m a)) := by
    have he : includeCircle m (compactReflection m a) = theta m (includeCircle m a) := by
      funext i
      cases i with
      | some i => rfl
      | none => exact map_inv Circle.toUnits _
    rw [show v = w.pullCircle u / (a / compactReflection m a) from rfl, map_div, map_div, he, w.pull_includeCircle]
  have hv' := E.realizes_mul hδ (v / u)
  rw [div_mul_cancel] at hv'
  have h := ha.mul (show ExtendsReal _ _ from hv')
  rw [hv, mul_assoc, rotate_twisted, ← mul_assoc, lift_twisted, mul_assoc] at h
  exact ⟨v / u, h.unique ((show ExtendsReal _ _ from hδ).mul ha) |>.symm⟩

theorem fixedClass_of_real (hδ : E.Realizes δ u) (hn : e.FixedReal δ n)
    (hg : ExtendsReal g n) (hg' : g ∈ Subgroup.normalizer E.rotate.range) : E.FixedClass g := by
  obtain ⟨v, hv⟩ := hn.2
  have h := (show ExtendsReal _ _ from hδ).mul hg
  rw [hv] at h
  have he := h.eq (hg.mul (E.realizes_mul hδ v))
  have hr : g⁻¹ * E.rotate (includeCircle m u) * g ∈ E.rotate.range := by
    apply (hg' _).mpr
    exact ⟨includeCircle m u, by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
      mul_inv_cancel_right]⟩
  obtain ⟨b, hb⟩ := hr
  have hb' : g * E.rotate b = E.rotate (includeCircle m u) * g := by rw [hb, ← mul_assoc, mul_inv_cancel_left]
  refine ⟨hg', b⁻¹ * includeCircle m (v * u), ?_⟩
  apply mul_left_cancel (a := E.rotate (includeCircle m u))
  rw [← mul_assoc, ← mul_assoc, ← hb', mul_assoc g, twisted, map_mul, map_inv,
    mul_assoc (E.rotate b)⁻¹, mul_inv_cancel_left]
  exact he

end ComplexChart

end EllipticPlanes

/-- Complexifying a normalizer of all compact rotations normalizes all complex rotations. -/
def RealEllipticRationalWeylStatement : Prop :=
  ∀ (m : ℕ) (d : ℝˣ) (s : PairSigns m) (e : Chart d s) (E : ComplexChart e) (n : full m d),
    n ∈ Subgroup.normalizer e.rotate.range →
    ∃ g : full m (complexUnit d), ExtendsReal g n ∧ g ∈ Subgroup.normalizer E.rotate.range

namespace RealEllipticRationalWeylStatement

variable (h : RealEllipticRationalWeylStatement) (hw : RealEllipticWeylStatement)
    {m : ℕ} {d : ℝˣ} {s : PairSigns m} {e : Chart d s} (E : ComplexChart e)
    {δ : full m d} {u : CompactElliptic m} (hδ : E.Realizes δ u)

include h hw hδ in
theorem fixed_iff (n : special m d) :
    e.FixedReal δ n.val ↔ ∃! w : SignedOrder m, E.HasOrder n.val w := by
  constructor
  · intro hn
    obtain ⟨g, hg, hg'⟩ := h m d s e E n.val hn.1
    obtain ⟨w, ⟨a, ha⟩, huniq⟩ := (hw m d s e E).2 ⟨g, hg.special_iff.mpr n.property⟩
      (E.fixedClass_of_real hδ hn hg hg')
    change g = E.lift w * E.rotate a at ha
    have hx := hg
    rw [ha] at hx
    obtain ⟨v, rfl⟩ := ((E.lift_real_iff w a).mp ⟨_, hx⟩).2
    refine ⟨w, ⟨v, hx⟩, ?_⟩
    rintro z ⟨b, hb⟩
    exact huniq z ⟨_, hg.eq hb⟩
  · rintro ⟨w, hw', _⟩
    exact E.fixedReal_of_order hδ hw'

include h hw hδ in
theorem fixed_signs (n : special m d) : e.FixedReal δ n.val ↔
    ∃! w : {v : SignedOrder m // v.pullSigns s = s}, E.HasOrder n.val w.val := by
  rw [fixed_iff h hw E hδ]
  constructor
  · rintro ⟨w, hw', hu⟩
    exact ⟨⟨w, E.order_signs hw'⟩, hw', fun z hz => Subtype.ext (hu z.val hz)⟩
  · rintro ⟨w, hw', hu⟩
    exact ⟨w.val, hw', fun z hz => congrArg Subtype.val (hu ⟨z, E.order_signs hz⟩ hz)⟩

end RealEllipticRationalWeylStatement

end Langlands.Endoscopy.Real
