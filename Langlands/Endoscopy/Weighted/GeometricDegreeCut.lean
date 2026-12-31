import Langlands.Endoscopy.Weighted.GeometricIntegralTest
import Langlands.Endoscopy.Weighted.RestrictedLevels

/-! # A degree truncation at the full adelic level -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily
open _root_.CategoryTheory
universe u t w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)]
  {S : ∀ i, LangSubgroup (G i)} {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
  (R : OrbitFamily S J I) (A : FrobeniusCentralizer R.center) (Λ : Type w)

/-- A truncation condition on the geometric cosets, invariant under
translation in degree zero. -/
structure DegreeCut where
  tests : ∀ i, (R.place i).GeometricTest
  degree : R.center → Λ
  onto : Function.Surjective degree
  same : ∀ t u, degree t = degree u ↔ t / u ∈ A.zeroDegree
  accepts : Adeles S ⧸ (restricted S).integral → Prop
  zero : ∀ t ∈ A.zeroDegree, ∀ x, accepts (R.embed t • x) ↔ accepts x
  frob : ∀ x, accepts ((restricted S).frobCoset x) ↔ accepts x
  compat : ∀ t, (restricted S).frob (R.embed t) = R.embed (A.frob t)

namespace DegreeCut
variable {R A Λ} (D : R.DegreeCut A Λ)

/-- The same geometric groupoid serves all twists of degree zero. -/
def geometric : (restricted S).GeometricCut A R.embed where
  keep x := R.geometricIntegral D.tests x ∧ D.accepts x
  principal a ha x := and_congr (R.geometricIntegral_smul D.tests a x)
    (D.zero _ (A.principal_zero ha) x)

variable (j : R.center)
  (hp : Function.Bijective A.principalFrob) (hc : Function.Bijective (restricted S).frobCoset)
  (hj : j ∈ A.zeroDegree)

include hp hc hj in
theorem twist : D.geometric.Twist j := by
  refine ⟨D.compat, hp, hc, ?_⟩
  intro x
  exact and_congr ((R.geometricIntegral_smul D.tests j _).trans
    (R.geometricIntegral_frob D.tests x)) ((D.zero j hj _).trans (D.frob x))

local notation "π₀" => Subgroup.quotientMapOfLE (LangSubgroup.fixed_le (restricted S))

/-- Degrees attained by translates passing the cut, before any twist filter. -/
def hits (c : R.Members) : Set Λ :=
  D.degree '' {t | D.accepts (R.embed t • π₀ (R.rep c))}

theorem shift (c : R.Members) (t : R.center) :
    D.accepts (π₀ (R.embed t • R.rep c)) ↔ D.degree t ∈ D.hits c := by
  have eq : ∀ x : Adeles S ⧸ (restricted S).fixed, π₀ (R.embed t • x) = R.embed t • π₀ x := by
    intro x
    induction x using QuotientGroup.induction_on with
    | _ g => rfl
  rw [eq]
  constructor
  · exact fun h => ⟨t, h, rfl⟩
  rintro ⟨a, ha, he⟩
  have h := D.zero _ ((D.same t a).mp he.symm) (R.embed a • π₀ (R.rep c))
  rw [smul_smul, ← map_mul, div_mul_cancel] at h
  exact h.mpr ha

/-- The exact coset model at the fixed integral level. -/
def truncation : (R.system A D.compat).Truncation j (R.Index A j) Λ :=
  R.truncation A j D.compat D.degree D.onto D.same (fun x => D.accepts (π₀ x))
    (fun c => D.hits c.val) (fun c => D.shift c.val)

include hp hc hj in
theorem compatible : (D.twist j hp hc hj).Compatible R.injective (D.truncation j) := by
  intro x _
  exact and_congr (R.geometricIntegral_pull D.tests x) Iff.rfl

variable (K : ∀ i, Subgroup (J i)) (Z : Finset V)

/-- Local comparison of compact and sample levels on the matching tuples. -/
structure Levels (R : OrbitFamily S J I) (A : FrobeniusCentralizer R.center) (j : R.center)
    (K : ∀ i, Subgroup (J i)) (Z : Finset V) : Prop where
  le : ∀ c : R.Index A j, ∀ i, R.level i (c.val.val i) ≤ K i
  outside : ∀ c : R.Index A j, ∀ i, i ∉ Z → K i ≤ R.level i (c.val.val i)
  index : ∀ c : R.Index A j, ∀ i ∈ Z, (R.level i (c.val.val i)).relIndex (K i) ≠ 0

variable (H : Levels R A j K Z)

include H in
theorem level_le (c : R.Index A j) : (D.truncation j).level c ≤ R.productLevel K :=
  R.stabilizer_le K c.val (H.le c)

include H in
theorem level_index (c : R.Index A j) :
    ((D.truncation j).level c).relIndex (R.productLevel K) ≠ 0 :=
  R.stabilizer_index_ne_zero K c.val Z (H.outside c) (H.index c)

variable (hk : R.productLevel K ≤ A.fixed)
  (hcl : (A.principal ⊓ A.fixed ⊔ R.productLevel K).relIndex A.fixed ≠ 0)
  (hu : Nat.card ↥(A.principal ⊓ R.productLevel K) ≠ 0) [Finite A.coinvariantMap.ker]

/-- The orbit table at product level. -/
def table := (D.truncation j).table (R.productLevel K) hk hcl hu
  (D.level_le j K Z H) (D.level_index j K Z H)

/-- The orbit table for each twist computes the corresponding fixed
structures of the common geometric truncation. -/
def tableEquiv [Finite (D.truncation j).Index] :
    (D.table j K Z H hk hcl hu).fibres.C ≌ Endofunctor.IsoAlgebra (D.twist j hp hc hj).functor :=
  (D.twist j hp hc hj).tableEquiv R.injective (D.truncation j) (D.compatible j hp hc hj)
    (R.productLevel K) hk hcl hu (D.level_le j K Z H) (D.level_index j K Z H)

end DegreeCut
end Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily
