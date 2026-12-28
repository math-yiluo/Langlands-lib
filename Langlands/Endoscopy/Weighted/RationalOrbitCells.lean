import Langlands.Endoscopy.Weighted.RestrictedOrbits
import Langlands.Endoscopy.Weighted.StableMeasure
import Mathlib.GroupTheory.DoubleCoset

/-! # Integral rational double cosets as local Frobenius orbits -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup
open MulAction
universe u v w r s t l
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {G : Type u} [Group G] (S : LangSubgroup G) (J : Type u) [CommGroup J]
  {F : Type v} [Field F] (D : LieSumData.{v,w,r,s,t,l} F) (K : Subgroup D.G)
  (X : Type*) [MulAction G X]

/-- Comparison on points between the rational Lie orbit data and a geometric
orbit with commutative stabilizer. The listed rational orbits exhaust the
rational points in this geometric orbit. -/
structure RationalChart where
  base : X
  sigma : X → X
  fixed_base : sigma base = base
  compat : ∀ (g : G) y, sigma (g • y) = S.frob g • sigma y
  embed : J →* G
  inj : Function.Injective embed
  centralizer : ∀ g : G, g • base = base ↔ g ∈ embed.range
  extend : D.G →* G
  fixed_group : ∀ h, S.frob (extend h) = extend h
  fixed_level : ∀ k ∈ S.fixed, ∃ h ∈ K, extend h = k
  level : ∀ h ∈ K, extend h ∈ S.fixed
  lift : D.L → X
  injective : Function.Injective lift
  action : ∀ (h : D.G) y, extend h • lift y = lift (h • y)
  rational : ∀ y, sigma y = y ↔ y ∈ Set.range lift
  transporter : D.C → G
  transport : ∀ c, (transporter c)⁻¹ • base = lift (D.point c)
  exhaust : ∀ y, lift y ∈ orbit G base → ∃ c, ∃ h : D.G, y = h⁻¹ • D.point c
  distinct : ∀ c d (h : D.G), h • D.point c = D.point d → c = d
  lattice : Set X
  invariant : ∀ k ∈ S.fixed, ∀ y, k • y ∈ lattice ↔ y ∈ lattice
  integral : ∀ y, lift y ∈ lattice ↔ y ∈ D.U

namespace RationalChart
variable {S J D K X} (P : S.RationalChart J D K X)

/-- Equality in the geometric orbit detects left translation by the
centralizer. -/
theorem move_iff (g h : G) : g⁻¹ • P.base = h⁻¹ • P.base ↔ ∃ a, P.embed a * g = h := by
  rw [eq_inv_smul_iff, ← mul_smul, P.centralizer]
  simp only [MonoidHom.mem_range, ← div_eq_mul_inv, eq_div_iff_mul_eq']

theorem fixed_iff (g : G) : P.sigma (g⁻¹ • P.base) = g⁻¹ • P.base ↔
    ∃ a, P.embed a = S.defect (QuotientGroup.mk g) := by
  rw [P.compat, P.fixed_base, map_inv, P.move_iff, S.defect_mk]
  simp only [eq_div_iff_mul_eq']

/-- Representatives at the fixed integral level. -/
def sample (c : D.C) (h : D.G) := P.transporter c * P.extend h

theorem image_sample (c : D.C) (h : D.G) :
    (P.sample c h)⁻¹ • P.base = P.lift (h⁻¹ • D.point c) := by
  rw [sample, mul_inv_rev, mul_smul, P.transport, ← map_inv, P.action]

theorem exists_twist (c : D.C) : ∃ a, P.embed a = S.defect (QuotientGroup.mk (P.transporter c)) := by
  rw [← P.fixed_iff, P.transport, P.rational]
  exact ⟨_, rfl⟩

def twist (c : D.C) := (P.exists_twist c).choose

theorem defect_sample (c : D.C) (h : D.G) :
    P.embed (P.twist c) = S.defect (QuotientGroup.mk (P.sample c h)) := by
  rw [twist, (P.exists_twist c).choose_spec, S.defect_mk, S.defect_mk, sample,
    map_mul, P.fixed_group, mul_div_mul_right_eq_div]

def test (x : G ⧸ S.fixed) : Prop := x.out⁻¹ • P.base ∈ P.lattice

theorem test_mk (g : G) : P.test (QuotientGroup.mk g) ↔ g⁻¹ • P.base ∈ P.lattice := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (s := S.fixed) g
  rw [test, hk, mul_inv_rev, mul_smul, P.invariant _ (S.fixed.inv_mem k.property)]

theorem stable (a : J) (x : G ⧸ S.fixed) : P.test (P.embed a • x) ↔ P.test x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    change P.test (QuotientGroup.mk (P.embed a * g)) ↔ _
    rw [P.test_mk, P.test_mk, ← (P.move_iff g _).mpr ⟨a, rfl⟩]

variable (D K) in
/-- Rational cells with integral inverse translate of the class point. -/
abbrev Cell (c : D.C) :=
  {d : DoubleCoset.Quotient (stabilizer D.G (D.point c) : Set D.G) (K : Set D.G) //
    d.out⁻¹ • D.point c ∈ D.U}

variable (D K) in
abbrev Labels := Σ c, Cell D K c

def rep (i : Labels D K) : G ⧸ S.fixed := QuotientGroup.mk (P.sample i.1 i.2.val.out)

theorem good (i : Labels D K) : P.test (P.rep i) := by
  rw [rep, P.test_mk, P.image_sample, P.integral]
  exact i.2.property

theorem cover (x : G ⧸ S.fixed) (hx : P.test x) (a : J) (ha : P.embed a = S.defect x) :
    ∃ i : Labels D K, ∃ t, P.embed t • P.rep i = x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    have hf := (P.fixed_iff g).mpr ⟨a, ha⟩
    obtain ⟨y, hy⟩ := (P.rational _).mp hf
    obtain ⟨c, h, rfl⟩ := P.exhaust y ⟨g⁻¹, hy.symm⟩
    let H := stabilizer D.G (D.point c)
    let d := DoubleCoset.mk H K h
    obtain ⟨z, hz, k, hk, hd⟩ := DoubleCoset.mk_out_eq_mul H K h
    have hz' : z⁻¹ • D.point c = D.point c := mem_stabilizer_iff.mp (H.inv_mem hz)
    have hi : (P.sample c d.out)⁻¹ • P.base = (g * P.extend k)⁻¹ • P.base := by
      rw [P.image_sample, show d.out = z * h * k from hd, mul_inv_rev, mul_inv_rev,
        mul_smul, mul_smul, hz', mul_inv_rev, mul_smul, ← hy, ← map_inv, P.action]
    have hd' : d.out⁻¹ • D.point c ∈ D.U := by
      rw [← P.integral, ← P.image_sample, hi, ← P.test_mk,
        QuotientGroup.mk_mul_of_mem g (P.level _ hk)]
      exact hx
    obtain ⟨t, ht⟩ := (P.move_iff _ _).mp hi
    refine ⟨⟨c, d, hd'⟩, t, ?_⟩
    change QuotientGroup.mk (P.embed t * P.sample c d.out) = QuotientGroup.mk g
    rw [ht, QuotientGroup.mk_mul_of_mem g (P.level _ hk)]

private theorem same_point {c d : D.C} (g h : D.G) (a b : J)
    (he : (QuotientGroup.mk (P.embed a * P.sample c g) : G ⧸ S.fixed) =
      QuotientGroup.mk (P.embed b * P.sample d h)) :
    ∃ k ∈ K, (g * k)⁻¹ • D.point c = h⁻¹ • D.point d := by
  obtain ⟨k, hk, he'⟩ := P.fixed_level _ (QuotientGroup.eq.mp he)
  have ht : P.embed a * P.sample c (g * k) = P.embed b * P.sample d h := by
    rw [sample, map_mul, ← mul_assoc (P.transporter c), ← mul_assoc (P.embed a), he']
    exact mul_inv_cancel_left (P.embed a * P.sample c g) (P.embed b * P.sample d h)
  have hmove : P.embed (b⁻¹ * a) * P.sample c (g * k) = P.sample d h := by
    rw [map_mul, map_inv, mul_assoc, ht, inv_mul_cancel_left]
  have hh := (P.move_iff _ _).mpr ⟨_, hmove⟩
  rw [P.image_sample, P.image_sample] at hh
  exact ⟨k, hk, P.injective hh⟩

theorem separate (i j : Labels D K) (a b : J)
    (he : P.embed a • P.rep i = P.embed b • P.rep j) : i = j := by
  obtain ⟨c, i⟩ := i
  obtain ⟨d, j⟩ := j
  obtain ⟨k, hk, ht⟩ := P.same_point (c := c) (d := d) i.val.out j.val.out a b he
  have hz : (j.val.out * (i.val.out * k)⁻¹) • D.point c = D.point d := by
    rw [mul_smul, ht, smul_inv_smul]
  obtain rfl := P.distinct _ _ _ hz
  have hh : DoubleCoset.mk (stabilizer D.G (D.point c)) K i.val.out =
      DoubleCoset.mk (stabilizer D.G (D.point c)) K j.val.out := by
    refine DoubleCoset.eq.mpr ⟨_, mem_stabilizer_iff.mpr hz, k, hk, ?_⟩
    rw [mul_assoc, inv_mul_cancel_right]
  rw [DoubleCoset.out_eq', DoubleCoset.out_eq'] at hh
  exact congrArg (Sigma.mk c) (Subtype.ext hh)

/-- The actual integral double cosets in each rational orbit give a local
list for the restricted product construction. -/
def orbits : S.LocalOrbits J (Labels D K) where
  embed := P.embed
  inj := P.inj
  test := P.test
  stable := P.stable
  rep := P.rep
  good := P.good
  twist i := P.twist i.1
  equation i := P.defect_sample i.1 _
  covers := P.cover
  separate := P.separate

end RationalChart
end Langlands.Endoscopy.Weighted.LangSubgroup
