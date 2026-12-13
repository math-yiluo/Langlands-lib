import Langlands.Covering.KazhdanPatterson.KPTraceGeometricSum

/-! # Scalar orbits of regular elliptic powers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant)
open JacquetLanglands BaseChange
open scoped Classical

variable {K : Type} [Field K] {n r : ℕ} {c : ℤ}
local notation "C" => ConjClasses (GeneralLinear r K)
local notation "A" => kpTraceCentralScalars Kˣ n r c

/-- Raise representatives to the specified power. -/
def kpTraceClassPower (n : ℕ) : ConjClasses (GeneralLinear r K) → ConjClasses (GeneralLinear r K) :=
  Quotient.lift (fun x => ConjClasses.mk (x ^ n)) (fun x y h =>
    ConjClasses.mk_eq_mk_iff_isConj.mpr ((show IsConj x y from h).pow n))

/-- Scalar orbit, restricted to the subgroup allowed by the center criterion. -/
def kpTraceScalarOrbit (n : ℕ) (c : ℤ) (X : C) : Set C :=
  Set.range fun a : kpTraceCentralScalars Kˣ n r c => kpTraceClassTranslate a.val X

/-- All rational scalar translates of the linear class. -/
def kpTraceLinearOrbit (X : C) : Set C := Set.range fun a : Kˣ => kpTraceClassTranslate a X

theorem kpTraceClassTranslate_mul (a b : Kˣ) (X : C) :
    kpTraceClassTranslate (a * b) X = kpTraceClassTranslate a (kpTraceClassTranslate b X) := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep X
  simp only [kpTraceClassTranslate_mk, map_mul, mul_assoc]

theorem kpTraceClassTranslate_one (X : C) : kpTraceClassTranslate 1 X = X := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep X
  rw [kpTraceClassTranslate_mk, map_one, one_mul]

theorem kpTraceScalarOrbit_eq_iff (X Y : C) :
    kpTraceScalarOrbit n c Y = kpTraceScalarOrbit n c X ↔ Y ∈ kpTraceScalarOrbit n c X := by
  constructor
  · intro h
    rw [← h]
    exact ⟨1, kpTraceClassTranslate_one _⟩
  · rintro ⟨a, rfl⟩
    ext Z
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b * a, kpTraceClassTranslate_mul _ _ _⟩
    · rintro ⟨b, rfl⟩
      refine ⟨b * a⁻¹, ?_⟩
      dsimp only
      rw [← kpTraceClassTranslate_mul, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right]

theorem kpTraceClassPower_translate (n : ℕ) (u : Kˣ) (X : C) :
    kpTraceClassPower n (kpTraceClassTranslate u X) = kpTraceClassTranslate (u ^ n) (kpTraceClassPower n X) := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep X
  change ConjClasses.mk ((scalar u * x) ^ n) = ConjClasses.mk (scalar (u ^ n) * x ^ n)
  have h : Commute (scalar u) x := Matrix.GeneralLinearGroup.scalar_commute _ _
  rw [h.mul_pow, map_pow]

theorem kpTrace_pow_mem_central (u : Kˣ) : u ^ n ∈ A :=
  mem_kpTraceCentralScalars.mpr ⟨u ^ ((r : ℤ) - 1 + 2 * r * c), by
    rw [← zpow_natCast, ← zpow_natCast u n, ← zpow_mul, ← zpow_mul, mul_comm]⟩

variable [CharZero K] [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (x : GeneralLinear r K)
    (hx : IsRegularElliptic (x ^ n))

include hζ hx in
/-- Every central translation taking an elliptic power to another power lifts to
exactly one scalar translation of the specified root classes. -/
theorem kpTrace_unique_scalar_lift (a : A) (Y : C)
    (ha : kpTraceClassTranslate a.val (ConjClasses.mk (x ^ n)) = kpTraceClassPower n Y) :
    ∃! u : Kˣ, u ^ n = a.val ∧ kpTraceClassTranslate u (ConjClasses.mk x) = Y := by
  obtain ⟨y, rfl⟩ := ConjClasses.exists_rep Y
  change ConjClasses.mk (scalar a.val * x ^ n) = ConjClasses.mk (y ^ n) at ha
  have hd := isConj_iff_eq.mp (determinant.map_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp ha))
  have hm := traceDeterminantScalar_mk a.property x
  rw [traceDeterminantScalar, hd, map_pow, ← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast] at hm
  have hm' : a.val ∈ (powMonoidHom (α := Kˣ) n).range := by
    rw [← QuotientGroup.eq_one_iff, ← hm]
    rw [QuotientGroup.eq_one_iff]
    exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hm'
  change v ^ n = a.val at hv
  have hc : Commute (scalar v) x := Matrix.GeneralLinearGroup.scalar_commute _ _
  have he : (scalar v * x) ^ n = scalar a.val * x ^ n := by rw [hc.mul_pow, ← map_pow, hv]
  have hy : IsRegularElliptic ((scalar v * x) ^ n) := by
    rw [he]
    exact isRegularElliptic_center_mul hx (GeneralLinear.scalarToCenter a.val)
  let e := ellipticPowerClassEquiv hζ (scalar v * x) hy
  let D : powerClassFiber n ((scalar v * x) ^ n) := ⟨_, y, rfl,
    ConjClasses.mk_eq_mk_iff_isConj.mp (by rw [he, ha])⟩
  obtain ⟨z, hz⟩ := e.surjective D
  have hz' : kpTraceClassTranslate (z.val * v) (ConjClasses.mk x) = ConjClasses.mk y := by
    rw [kpTraceClassTranslate_mul]
    exact congrArg Subtype.val hz
  refine ⟨z.val * v, ⟨by rw [mul_pow, (mem_rootsOfUnity ..).mp z.property, one_mul, hv], hz'⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  let t : rootsOfUnity n K := ⟨w / v, (mem_rootsOfUnity ..).mpr (by rw [div_pow, hw, hv, div_self'])⟩
  have ht : t = z := by
    apply e.injective
    rw [hz]
    apply Subtype.ext
    change kpTraceClassTranslate (w / v) (kpTraceClassTranslate v (ConjClasses.mk x)) = ConjClasses.mk y
    rw [← kpTraceClassTranslate_mul, div_mul_cancel, hw']
  rw [← ht]
  exact (div_mul_cancel w v).symm

include hζ hx in
theorem kpTrace_linear_orbit_iff (Y : C) :
    kpTraceScalarOrbit n c (kpTraceClassPower n Y) = kpTraceScalarOrbit n c (ConjClasses.mk (x ^ n)) ↔
    Y ∈ kpTraceLinearOrbit (ConjClasses.mk x) := by
  rw [kpTraceScalarOrbit_eq_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨u, hu, _⟩ := kpTrace_unique_scalar_lift hζ x hx a Y ha
    exact ⟨u, hu.2⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u ^ n, kpTrace_pow_mem_central u⟩, (kpTraceClassPower_translate n u (ConjClasses.mk x)).symm⟩

include hζ hx in
theorem kpTrace_stabilizer_card (c : ℤ) :
    Nat.card {u : Kˣ // kpTraceClassTranslate u (ConjClasses.mk x) = ConjClasses.mk x} =
    Nat.card {a : kpTraceCentralScalars Kˣ n r c //
      kpTraceClassTranslate a.val (ConjClasses.mk (x ^ n)) = ConjClasses.mk (x ^ n)} := by
  let p : {u : Kˣ // kpTraceClassTranslate u (ConjClasses.mk x) = ConjClasses.mk x} →
      {a : kpTraceCentralScalars Kˣ n r c //
        kpTraceClassTranslate a.val (ConjClasses.mk (x ^ n)) = ConjClasses.mk (x ^ n)} := fun u =>
    ⟨⟨u.val ^ n, kpTrace_pow_mem_central u.val⟩, (kpTraceClassPower_translate _ _ _).symm.trans
      (congrArg (kpTraceClassPower n) u.property)⟩
  apply Nat.card_congr (Equiv.ofBijective p _)
  constructor
  · intro u v huv
    have h := kpTrace_unique_scalar_lift hζ x hx (p v).val (ConjClasses.mk x) (p v).property
    exact Subtype.ext (h.unique ⟨congrArg (fun z => z.val.val) huv, u.property⟩ ⟨rfl, v.property⟩)
  · intro a
    obtain ⟨u, hu, _⟩ := kpTrace_unique_scalar_lift hζ x hx a.val (ConjClasses.mk x) a.property
    exact ⟨⟨u, hu.2⟩, Subtype.ext (Subtype.ext hu.1)⟩

omit [NeZero n] [CharZero K] in
theorem kpTrace_stabilizer_card_pos (hr : 0 < r) :
    0 < Nat.card {u : Kˣ // kpTraceClassTranslate u (ConjClasses.mk x) = ConjClasses.mk x} := by
  let : NeZero r := ⟨hr.ne'⟩
  let t : {u : Kˣ // kpTraceClassTranslate u (ConjClasses.mk x) = ConjClasses.mk x} →
      rootsOfUnity r K := fun u => ⟨u.val, by
    have he := isConj_iff_eq.mp (determinant.map_isConj
      (ConjClasses.mk_eq_mk_iff_isConj.mp (show ConjClasses.mk (scalar u.val * x) = _ from u.property)))
    rw [map_mul, show determinant (scalar u.val : GeneralLinear r K) = u.val ^ r by
      rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]] at he
    exact (mem_rootsOfUnity ..).mpr (mul_right_cancel (he.trans (one_mul _).symm))⟩
  let := Finite.of_injective t (fun _ _ h => Subtype.ext (congrArg (fun z : rootsOfUnity r K => z.val) h))
  have : Nonempty {u : Kˣ // kpTraceClassTranslate u (ConjClasses.mk x) = ConjClasses.mk x} :=
    ⟨1, kpTraceClassTranslate_one _⟩
  exact Nat.card_pos

end Langlands.KazhdanPatterson
