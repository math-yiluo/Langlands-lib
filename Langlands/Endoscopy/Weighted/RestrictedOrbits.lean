import Langlands.Endoscopy.Weighted.RestrictedCosets
import Langlands.Endoscopy.Weighted.FrobeniusTruncation

/-! # Local representatives for adelic Frobenius orbits -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup
open Filter
universe u t w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- A local list of orbits satisfying an integral test and with defect in the
centralizer. The integral test on cosets is separate from membership of a
group element in the model subgroup. -/
structure LocalOrbits {G : Type u} [Group G] (S : LangSubgroup G)
    (J : Type u) [CommGroup J] (I : Type t) where
  embed : J →* G
  inj : Function.Injective embed
  test : G ⧸ S.fixed → Prop
  stable : ∀ t x, test (embed t • x) ↔ test x
  rep : I → G ⧸ S.fixed
  good : ∀ i, test (rep i)
  twist : I → J
  equation : ∀ i, embed (twist i) = S.defect (rep i)
  covers : ∀ x, test x → ∀ a, embed a = S.defect x → ∃ i t, embed t • rep i = x
  separate : ∀ i k t u, embed t • rep i = embed u • rep k → i = k

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)]
  {S : ∀ i, LangSubgroup (G i)} {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}

/-- At almost all places an orbit having an integral representative has a
chosen integral representative. -/
structure OrbitFamily (S : ∀ i, LangSubgroup (G i)) (J : V → Type u) [∀ i, CommGroup (J i)]
    (I : V → Type t) where
  place : ∀ i, (S i).LocalOrbits (J i) (I i)
  normalized : ∀ᶠ i in cofinite, ∀ c t,
    ((place i).embed t • (place i).rep c).out ∈ (S i).integral →
      ((place i).rep c).out ∈ (S i).integral

namespace OrbitFamily
variable (R : OrbitFamily S J I)

abbrev center := RestrictedProduct J (fun i => (S i).integral.comap (R.place i).embed) cofinite

/-- The adelic embedding uses the preimages of the model subgroups. -/
def embed : R.center →* Adeles S where
  toFun t := RestrictedProduct.mk (fun i => (R.place i).embed (t i)) t.property
  map_one' := RestrictedProduct.ext _ _ fun i => map_one (R.place i).embed
  map_mul' _ _ := RestrictedProduct.ext _ _ fun i => map_mul (R.place i).embed _ _

theorem injective : Function.Injective R.embed := by
  intro a b h
  exact RestrictedProduct.ext _ _ fun i => (R.place i).inj (congrArg (fun x : Adeles S => x i) h)

abbrev Members := {c : ∀ i, I i // ∀ᶠ i in cofinite, ((R.place i).rep (c i)).out ∈ (S i).integral}

def rep (c : R.Members) : Adeles S ⧸ (restricted S).fixed :=
  glue S (fun i => (R.place i).rep (c.val i)) c.property

theorem localize_rep (c : R.Members) (i : V) :
    localize S (R.rep c) i = (R.place i).rep (c.val i) := localize_glue S _ _ _

/-- The tuple of parameters is automatically restricted since its image is
the defect of an adelic representative. -/
def parameter (c : R.Members) : R.center :=
  RestrictedProduct.mk (fun i => (R.place i).twist (c.val i)) (by
    apply ((restricted S).defect (R.rep c)).property.mono
    intro i hi
    change (restricted S).defect (R.rep c) i ∈ (S i).integral at hi
    rw [restricted_defect, localize_rep, ← (R.place i).equation] at hi
    exact hi)

theorem parameter_eq (c : R.Members) : R.embed (R.parameter c) = (restricted S).defect (R.rep c) := by
  apply RestrictedProduct.ext
  intro i
  rw [restricted_defect, localize_rep]
  exact (R.place i).equation _

def test (x : Adeles S ⧸ (restricted S).fixed) : Prop := ∀ i, (R.place i).test (localize S x i)

theorem test_smul (t : R.center) (x : Adeles S ⧸ (restricted S).fixed) :
    R.test (R.embed t • x) ↔ R.test x := by
  apply forall_congr'
  intro i
  rw [localize_smul]
  exact (R.place i).stable (t i) _

theorem test_rep (c : R.Members) : R.test (R.rep c) := by
  intro i
  rw [localize_rep]
  exact (R.place i).good _

theorem separate (c d : R.Members) (t u : R.center)
    (h : R.embed t • R.rep c = R.embed u • R.rep d) : c = d := by
  apply Subtype.ext
  funext i
  have hi := congrArg (fun x => localize S x i) h
  rw [localize_smul, localize_smul, localize_rep, localize_rep] at hi
  exact (R.place i).separate _ _ (t i) (u i) hi

def level (i : V) (c : I i) : Subgroup (J i) :=
  (MulAction.stabilizer (G i) ((R.place i).rep c)).comap (R.place i).embed

theorem fixes_iff (c : R.Members) (t : R.center) :
    R.embed t • R.rep c = R.rep c ↔ ∀ i, t i ∈ R.level i (c.val i) := by
  constructor
  · intro h i
    have hi := congrArg (fun x => localize S x i) h
    rw [localize_smul, localize_rep] at hi
    exact hi
  · intro h
    apply localize_ext
    intro i
    rw [localize_smul, localize_rep]
    exact h i

private theorem integral_mover {H : Type u} [Group H] (T : LangSubgroup H) (a : H)
    (x : H ⧸ T.fixed) (hx : x.out ∈ T.integral) (ha : (a • x).out ∈ T.integral) :
    a ∈ T.integral := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    change (QuotientGroup.mk (a * g) : H ⧸ T.fixed).out ∈ T.integral at ha
    exact (T.integral.mul_mem_cancel_right ((T.integral_out_mk g).mp hx)).mp
      ((T.integral_out_mk _).mp ha)

theorem covers (x : Adeles S ⧸ (restricted S).fixed) (hx : R.test x)
    (a : R.center) (ha : R.embed a = (restricted S).defect x) :
    ∃ c : R.Members, ∃ t : R.center, R.embed t • R.rep c = x := by
  have hh (i : V) : (R.place i).embed (a i) = (S i).defect (localize S x i) := by
    rw [← restricted_defect, ← ha]
    rfl
  choose c t ht using fun i => (R.place i).covers _ (hx i) _ (hh i)
  have hc : ∀ᶠ i in cofinite, ((R.place i).rep (c i)).out ∈ (S i).integral := by
    filter_upwards [R.normalized, localize_integral S x] with i hi hxi
    exact hi (c i) (t i) (by rwa [ht])
  have hm : ∀ᶠ i in cofinite, (R.place i).embed (t i) ∈ (S i).integral := by
    filter_upwards [hc, localize_integral S x] with i hi hxi
    exact integral_mover (S i) _ _ hi (by rwa [ht])
  refine ⟨⟨c, hc⟩, RestrictedProduct.mk t hm, localize_ext S ?_⟩
  intro i
  rw [localize_smul, localize_rep]
  exact ht i

variable (A : FrobeniusCentralizer R.center) (j : R.center)
  (hf : ∀ t, (restricted S).frob (R.embed t) = R.embed (A.frob t))

/-- Among the restricted tuples retain exactly the required obstruction class. -/
abbrev Index := {c : R.Members // R.parameter c / j ∈ A.principal ⊔ A.boundary.range}

abbrev system := (restricted S).cosets A R.embed R.injective hf

theorem matching (c : R.Index A j) : (R.system A hf).Matches j (R.rep c.val) :=
  ⟨R.parameter c.val, ((restricted S).fix_iff_defect A R.embed R.injective hf _ _).mpr
    (R.parameter_eq c.val), c.property⟩

theorem cover_matches (x : Adeles S ⧸ (restricted S).fixed) (hx : R.test x)
    (hm : (R.system A hf).Matches j x) :
    ∃ c : R.Index A j, ∃ t : R.center, R.embed t • R.rep c.val = x := by
  obtain ⟨a, ha, hclass⟩ := hm
  obtain ⟨c, t, ht⟩ := R.covers x hx a
    (((restricted S).fix_iff_defect A R.embed R.injective hf _ _).mp ha)
  have hp : (R.system A hf).Fix (R.parameter c) (R.rep c) :=
    ((restricted S).fix_iff_defect A R.embed R.injective hf _ _).mpr (R.parameter_eq c)
  have he := ((R.system A hf).fix_translate _ t _).mpr hp
  change (R.system A hf).Fix _ (R.embed t • R.rep c) at he
  rw [ht] at he
  rw [← he.unique ha, mul_div_assoc] at hclass
  have hb : A.boundary t ∈ A.principal ⊔ A.boundary.range :=
    (show A.boundary.range ≤ A.principal ⊔ A.boundary.range from le_sup_right) ⟨t, rfl⟩
  exact ⟨⟨c, (Subgroup.mul_mem_cancel_left _ hb).mp hclass⟩, t, ht⟩

/-- Apply a degree shift test to the assembled orbits. -/
def truncation {Λ : Type w} (degree : R.center → Λ) (onto : Function.Surjective degree)
    (same : ∀ t u, degree t = degree u ↔ t / u ∈ A.zeroDegree)
    (accepts : Adeles S ⧸ (restricted S).fixed → Prop) (hits : R.Index A j → Set Λ)
    (shift : ∀ c t, accepts (R.embed t • R.rep c.val) ↔ degree t ∈ hits c) :
    (R.system A hf).Truncation j (R.Index A j) Λ where
  integral := R.test
  stable := R.test_smul
  accepts := accepts
  rep c := R.rep c.val
  good c := R.test_rep c.val
  matching := R.matching A j hf
  covers := R.cover_matches A j hf
  separate _ _ t u h := Subtype.ext (R.separate _ _ t u h)
  degree := degree
  onto := onto
  same := same
  hits := hits
  shift := shift

end OrbitFamily
end Langlands.Endoscopy.Weighted.LangSubgroup
