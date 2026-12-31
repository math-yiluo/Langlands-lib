import Langlands.Endoscopy.SimultaneousTransfer.OrbitFactors
import Langlands.Endoscopy.SimultaneousTransfer.OrbitSeparation

/-! # Quotients of normalized factors on the rational classes

The results using `CycleLabel` or `HasRowDiagrams` require witnesses with the
torus correspondence. In `shift_iff_classRatio` each of the two rows has
its own diagram hypothesis.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme LocalDuality StableRepresentatives
open scoped PointInstances
open private RowAt.CycleLabel.ratio from Langlands.Endoscopy.SimultaneousTransfer.OrbitFactors
open private RowAt.ratio from Langlands.Endoscopy.SimultaneousTransfer.RowVariation

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {p : Regular Z.X.α}

local notation "m" => Z.X.D.model p
local notation "S" => Z.rationalClasses p

namespace RowAt
variable (r s b : Z.RowAt p)

omit [CharZero F] in
/-- The normalization at `p` leaves the source character in the numerator. -/
theorem relativeFactor_conj {q t : Regular Z.X.α} {g : rationalPoints Z.X.G}
    (hg : (rationalTwist Z.X.α).conj g q.val = t.val) :
    r.relativeFactor t = (Z.X.D.ω g : ℂ) * r.relativeFactor q := by
  let e := r.index.1
  let δ := r.index.2.val
  have diagonal : geometricConjugate (Z.upper e).φ
      ((Z.upper e).E.includeCenter 1 * δ.val) δ.val := by
    rw [map_one, one_mul]
    exact ⟨1, twistedSpace_conj_one _ _⟩
  have h := (Z.main e).A.law δ δ 1 diagonal g q.val
  rw [hg, map_one, inv_one, Units.val_one, one_mul] at h
  have he : Z.factor r.index t = (Z.X.D.ω g : ℂ) * Z.factor r.index q := h
  rw [relativeFactor, relativeFactor, he, mul_assoc]

/-- An absolute cycle label constant on rational classes can only occur
for a trivial source character. -/
theorem CycleLabel.trivial_omega {r : Z.RowAt p} {χ : ↥(S) →* ℂˣ} (h : r.CycleLabel χ)
    (g : rationalPoints Z.X.G) : Z.X.D.ω g = 1 := by
  have hp : geometricConjugate Z.X.α p.val p.val := ⟨1, twistedSpace_conj_one _ _⟩
  obtain ⟨a, ha⟩ := (m).exists_class hp
  have hg := ha.translate g
  have hm : (rationalTwist Z.X.α).conj g p.val ∈ Z.fiber r.index := by
    apply r.geometric_mem
    apply (geometricConjugate_iff _ _ _).mpr
    obtain ⟨x, _, hx, _⟩ := hg
    exact ⟨x, hx⟩
  let q : Regular Z.X.α := ⟨(rationalTwist Z.X.α).conj g p.val, hm.2.1⟩
  have he : r.relativeFactor q = r.relativeFactor p :=
    (RowAt.CycleLabel.ratio h (q := q) hm hg).trans
      (RowAt.CycleLabel.ratio h (q := p) r.mem ha).symm
  apply Units.ext
  apply mul_right_cancel₀ (r.relativeFactor_ne_zero r.mem)
  rw [Units.val_one, one_mul, ← r.relativeFactor_conj (q := p) (t := q) (g := g) rfl, he]

/-- Divide two rows after normalizing each at the same source point. -/
def quotientAt (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber b.index) : ℂˣ :=
  Units.mk0 (r.relativeFactor q / b.relativeFactor q)
    (div_ne_zero (r.relativeFactor_ne_zero ((r.same b).symm ▸ hq)) (b.relativeFactor_ne_zero hq))

theorem quotientAt_eq {q t : Regular Z.X.α} (hq : q.val ∈ Z.fiber b.index)
    (ht : t.val ∈ Z.fiber b.index) {a : (m).ClassKernel}
    (ha : (m).RepresentsClass q.val a) (ha' : (m).RepresentsClass t.val a) :
    r.quotientAt b q hq = r.quotientAt b t ht := by
  obtain ⟨g, hg⟩ := ha.conjugate ha'
  apply Units.ext
  change r.relativeFactor q / b.relativeFactor q = r.relativeFactor t / b.relativeFactor t
  rw [r.relativeFactor_conj hg, b.relativeFactor_conj hg, mul_div_mul_left _ _ (Units.ne_zero _)]

/-- The normalized quotient on rational conjugacy classes. -/
def classRatio (a : (m).ClassKernel) : ℂˣ :=
  let R := Z.representatives b.index
  let i := (R.classEquiv (m) b.mem).symm a
  r.quotientAt b i.val (R.classes.mem i)

theorem classRatio_apply {a : (m).ClassKernel} {q : Regular Z.X.α}
    (hq : q.val ∈ Z.fiber b.index) (ha : (m).RepresentsClass q.val a) :
    r.classRatio b a = r.quotientAt b q hq := by
  let R := Z.representatives b.index
  let i := (R.classEquiv (m) b.mem).symm a
  have hi := R.classEquiv_spec (m) b.mem i
  dsimp only [i] at hi
  rw [Equiv.apply_symm_apply] at hi
  exact r.quotientAt_eq b (R.classes.mem i) hq hi ha

theorem classRatio_mul (a : (m).ClassKernel) :
    r.classRatio s a * s.classRatio b a = r.classRatio b a := by
  let R := Z.representatives b.index
  obtain ⟨i, rfl⟩ := (R.classEquiv (m) b.mem).surjective a
  have ha := R.classEquiv_spec (m) b.mem i
  have hi : i.val.val ∈ Z.fiber b.index := R.classes.mem i
  have hs : i.val.val ∈ Z.fiber s.index := (s.same b).symm ▸ hi
  rw [r.classRatio_apply s hs ha, s.classRatio_apply b hi ha, r.classRatio_apply b hi ha]
  apply Units.ext
  rw [Units.val_mul]
  exact div_mul_div_cancel₀ (s.relativeFactor_ne_zero hs)

theorem classRatio_orbit (compat : Z.Compatible) (h : Z.rowOrbit r.index = Z.rowOrbit s.index) :
    r.classRatio b = s.classRatio b := by
  funext a
  let R := Z.representatives b.index
  obtain ⟨i, rfl⟩ := (R.classEquiv (m) b.mem).surjective a
  have ha := R.classEquiv_spec (m) b.mem i
  have hi : i.val.val ∈ Z.fiber b.index := R.classes.mem i
  rw [r.classRatio_apply b hi ha, s.classRatio_apply b hi ha]
  apply Units.ext
  exact congrArg (fun z : ℂ => z / b.relativeFactor i.val)
    (congrArg (LocalFamily.relativeFactor compat i.val p) h)

variable {r b}

theorem Shift.classRatio_eq {q : Regular Z.X.α} {hq : q.val ∈ Z.fiber b.index}
    {v : ℂˣ} (h : r.Shift b q hq v) {a : (m).ClassKernel} (ha : (m).RepresentsClass q.val a) :
    r.classRatio b a = v := by
  rw [r.classRatio_apply b hq ha]
  apply Units.ext
  exact (div_eq_iff (b.relativeFactor_ne_zero hq)).mpr h.ratio_eq

theorem shift_iff_classRatio (hr : (Z.main r.index.1).HasRowDiagrams)
    (hb : (Z.main b.index.1).HasRowDiagrams) {q : Regular Z.X.α} {hq : q.val ∈ Z.fiber b.index}
    {v : ℂˣ} {a : (m).ClassKernel} (ha : (m).RepresentsClass q.val a) :
    r.Shift b q hq v ↔ r.classRatio b a = v := by
  refine ⟨fun h => h.classRatio_eq ha, fun h => ?_⟩
  have hq' : q.val ∈ Z.fiber r.index := (r.same b).symm ▸ hq
  refine ⟨(roots_one hr q hq').trans (roots_one hb q hq).symm, ?_⟩
  rw [r.classRatio_apply b hq ha] at h
  have he : r.relativeFactor q = v.val * b.relativeFactor q :=
    (div_eq_iff (b.relativeFactor_ne_zero hq)).mp (congrArg Units.val h)
  unfold relativeFactor at he
  rw [RowAt.ratio r q hq', RowAt.ratio b q hq, roots_one hr q hq', roots_one hb q hq,
    one_mul, one_mul] at he
  exact Units.ext he

end RowAt
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
