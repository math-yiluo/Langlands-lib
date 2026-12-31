import Langlands.Endoscopy.SimultaneousTransfer.DenseRestriction
import Langlands.Endoscopy.SimultaneousTransfer.RegularNormBound
import Langlands.Endoscopy.SimultaneousTransfer.TestFamilies

/-! # Simultaneous transfer on the domain of elliptic matching -/
noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace Matching
variable {A B : Tests.{u,v}} {m : Matching A B} {x z : A.Q} {y t : B.Q}

theorem Solves.add (h : m.Solves x y) (k : m.Solves z t) : m.Solves (x + z) (y + t) := by
  intro j
  rw [map_add, h j, k j, map_add]

theorem Solves.smul (h : m.Solves x y) (a : ℂ) : m.Solves (a • x) (a • y) := by
  intro j
  rw [map_smul, h j, map_smul]

end Matching

namespace LocalFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)

/-- Source classes for which each elliptic system separately admits a solution. -/
def transferDomain : Submodule ℂ Z.X.tests.Q where
  carrier := {x | ∀ e, ∃ y, (Z.main e).rows.Solves x y}
  zero_mem' := fun _ => ⟨0, fun j => by rw [map_zero, map_zero]⟩
  add_mem' := by
    intro x z hx hz e
    obtain ⟨y, hy⟩ := hx e
    obtain ⟨t, ht⟩ := hz e
    exact ⟨_, hy.add ht⟩
  smul_mem' := by
    intro a x hx e
    obtain ⟨y, hy⟩ := hx e
    exact ⟨_, hy.smul a⟩

omit [CharZero F] in
theorem transferDomain_eq_top_iff : Z.transferDomain = ⊤ ↔ Z.TopExists := by
  constructor
  · intro hd e f
    have hx : Z.X.tests.classOf f ∈ Z.transferDomain := hd.symm ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := hx e
    obtain ⟨g, rfl⟩ := (Z.Y (Z.top e)).tests.kernel.mkQ_surjective y
    exact ⟨g, ((Z.main e).rows.solves_iff f g).mp hy⟩
  · intro ht
    apply top_unique
    intro x _ e
    obtain ⟨f, rfl⟩ := Z.X.tests.kernel.mkQ_surjective x
    obtain ⟨g, hg⟩ := ht e f
    exact ⟨_, ((Z.main e).rows.solves_iff f g).mpr hg⟩

theorem regular_mem_transferDomain (var : ∀ e, (Z.main e).SliceVariation)
    (f : SchwartzBruhat (rationalPoints Z.X.G))
    (hf : ∀ p, f p ≠ 0 → Nonempty (RegularModel Z.X.α p)) :
    Z.X.tests.classOf f ∈ Z.transferDomain := by
  intro e
  obtain ⟨g, _, hg⟩ := (Z.main e).transfer_regular f (var e) hf
  exact ⟨_, ((Z.main e).rows.solves_iff f g).mpr hg⟩

variable (R : RowLaws.{u}) (C : Z.Compatible)

include C in
theorem pair_generic (e : Z.Ell) (r : Z.Relevant e) (p : Z.Proper)
    (hp : Z.label (Z.pair e r) = some p) {x : Z.X.tests.Q} {y : (Z.Y (Z.top e)).tests.Q}
    (h : (Z.main e).rows.Solves x y)
    (a : (Z.Y (Z.pair e r)).tests.Q ≃ₗ[ℂ] (Z.Y (Z.pair e r)).tests.Q)
    (ha : a ∈ (Z.sym (Z.pair e r)).group R.toDescentLaws) :
    (Z.lower p _ hp).GenericSolution ((Z.sourceLevi p).constant R.toDescentLaws x)
      (a ((Z.targetLevi e r).restrict R.toDescentLaws y)) := by
  obtain ⟨c, hc, rfl⟩ := ha
  obtain ⟨g, k, act⟩ := C.action e r p hp c hc
  exact (Z.main e).generic_relevant R (Z.lower p _ hp) (Z.sourceLevi p) (Z.targetLevi e r)
    c (C.relevant e r p hp) g k act h

include C in
private theorem coordinates (x : Z.transferDomain) (i : Z.Plus) :
    ∃ y : (Z.Y i).tests.Q,
      (∀ e (hi : i = Z.top e), (Z.main e).rows.Solves x.val (hi ▸ y)) ∧
      ∀ p (hp : Z.label i = some p), (Z.lower p i hp).GenericSolution
        ((Z.sourceLevi p).constant R.toDescentLaws x.val) y := by
  rcases Z.covered i with ⟨e, rfl⟩ | ⟨e, r, rfl⟩
  · obtain ⟨y, hy⟩ := x.property e
    refine ⟨y, ?_, ?_⟩
    · intro e' he
      obtain rfl := Z.top.injective he
      exact hy
    · intro p hp
      rw [(Z.top_iff _).mpr ⟨e, rfl⟩] at hp
      contradiction
  · obtain ⟨y, hy⟩ := x.property e
    refine ⟨(Z.targetLevi e r).restrict R.toDescentLaws y, ?_, ?_⟩
    · intro e' he
      exact (Z.proper e r ((Z.top_iff _).mpr ⟨e', he.symm⟩)).elim
    · intro p hp
      exact Z.pair_generic R C e r p hp hy 1 (Subgroup.one_mem _)

include C in
/-- The independently solvable elliptic equations suffice for a simultaneous class. -/
theorem simultaneous_exists (x : Z.transferDomain) :
    ∃ t : (Z.diagram R.toDescentLaws).simultaneous,
      ∀ e, (Z.main e).rows.Solves x.val (t.val (Z.top e)) := by
  choose y htop hlow using Z.coordinates R C x
  have h (e : Z.Ell) : (Z.main e).rows.Solves x.val (y (Z.top e)) := htop _ e rfl
  have agree (e : Z.Ell) (r : Z.Relevant e) (a) (ha : a ∈ (Z.sym (Z.pair e r)).group R.toDescentLaws) :
      a ((Z.targetLevi e r).restrict R.toDescentLaws (y (Z.top e))) = y (Z.pair e r) := by
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (Z.proper e r)
    exact (Z.pair_generic R C e r p hp (h e) a ha).unique R.locallyConstant (hlow _ p hp)
  have rel (e : Z.Ell) (r : Z.Relevant e) :
      (Z.targetLevi e r).restrict R.toDescentLaws (y (Z.top e)) = y (Z.pair e r) :=
    agree e r 1 (Subgroup.one_mem _)
  refine ⟨⟨y, ?_, rel, ?_⟩, h⟩
  · intro i a ha
    rcases Z.covered i with ⟨e, rfl⟩ | ⟨e, r, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := ha
      exact (h e).compare ((Z.main e).top R c (C.top e c hc)) (h e)
    · exact (congrArg a (rel e r).symm).trans (agree e r a ha)
  · intro e r
    exact (h e).vanish ((Z.main e).irrelevant R (Z.other e r) (C.irrelevant e r))

theorem simultaneous_unique {x : Z.X.tests.Q} {t s : (Z.diagram R.toDescentLaws).simultaneous}
    (ht : ∀ e, (Z.main e).rows.Solves x (t.val (Z.top e)))
    (hs : ∀ e, (Z.main e).rows.Solves x (s.val (Z.top e))) : t = s := by
  apply projectionInjective _ (Z.covers R.toDescentLaws)
  funext e
  exact (ht e).unique ((Z.main e).determines R.toDescentLaws) (hs e)

/-- The unique compatible family of stable classes on the elliptic transfer domain. -/
def domainTransfer : Z.transferDomain →ₗ[ℂ] (Z.diagram R.toDescentLaws).simultaneous where
  toFun x := (Z.simultaneous_exists R C x).choose
  map_add' x z := Z.simultaneous_unique R (Z.simultaneous_exists R C (x + z)).choose_spec
    fun e => ((Z.simultaneous_exists R C x).choose_spec e).add
      ((Z.simultaneous_exists R C z).choose_spec e)
  map_smul' a x := Z.simultaneous_unique R (Z.simultaneous_exists R C (a • x)).choose_spec
    fun e => ((Z.simultaneous_exists R C x).choose_spec e).smul a

theorem domainTransfer_solves (x : Z.transferDomain) (e : Z.Ell) :
    (Z.main e).rows.Solves x.val ((Z.domainTransfer R C x).val (Z.top e)) :=
  (Z.simultaneous_exists R C x).choose_spec e

include C in
theorem simultaneous_generic {x : Z.X.tests.Q} {t : (Z.diagram R.toDescentLaws).simultaneous}
    (h : ∀ e, (Z.main e).rows.Solves x (t.val (Z.top e)))
    (p : Z.Proper) (i : Z.Plus) (hi : Z.label i = some p) :
    (Z.lower p i hi).GenericSolution ((Z.sourceLevi p).constant R.toDescentLaws x) (t.val i) := by
  rcases Z.covered i with ⟨e, rfl⟩ | ⟨e, r, rfl⟩
  · rw [(Z.top_iff _).mpr ⟨e, rfl⟩] at hi
    contradiction
  · have he : (Z.targetLevi e r).restrict R.toDescentLaws (t.val (Z.top e)) =
        t.val (Z.pair e r) := t.property.2.1 e r
    rw [← he]
    exact Z.pair_generic R C e r p hi (h e) 1 (Subgroup.one_mem _)

include C in
/-- Every proper coordinate with slice variation satisfies all the lower equations. -/
theorem simultaneous_lower {x : Z.X.tests.Q} {t : (Z.diagram R.toDescentLaws).simultaneous}
    (h : ∀ e, (Z.main e).rows.Solves x (t.val (Z.top e)))
    (p : Z.Proper) (i : Z.Plus) (hi : Z.label i = some p)
    (var : (Z.lower p i hi).SliceVariation) :
    (Z.lower p i hi).rows.Solves ((Z.sourceLevi p).constant R.toDescentLaws x) (t.val i) :=
  (Z.simultaneous_generic R C (t := t) h p i hi).solves R.locallyConstant var

include C in
theorem mem_transferDomain_iff (x : Z.X.tests.Q) :
    x ∈ Z.transferDomain ↔ ∃! t : (Z.diagram R.toDescentLaws).simultaneous,
      ∀ e, (Z.main e).rows.Solves x (t.val (Z.top e)) := by
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := Z.simultaneous_exists R C ⟨x, hx⟩
    exact ⟨t, ht, fun s hs => Z.simultaneous_unique R hs ht⟩
  · rintro ⟨t, ht, _⟩ e
    exact ⟨_, ht e⟩

include C in
theorem simultaneous_regular (var : ∀ e, (Z.main e).SliceVariation)
    (f : SchwartzBruhat (rationalPoints Z.X.G))
    (hf : ∀ p, f p ≠ 0 → Nonempty (RegularModel Z.X.α p)) :
    ∃! t : (Z.diagram R.toDescentLaws).simultaneous,
      ∀ e, (Z.main e).rows.Solves (Z.X.tests.classOf f) (t.val (Z.top e)) :=
  (Z.mem_transferDomain_iff R C _).mp (Z.regular_mem_transferDomain var f hf)

include C in
/-- The existence of a linear simultaneous transfer on the whole source is
equivalent to separate matching on the elliptic coordinates. -/
theorem topExists_iff_simultaneous :
    Z.TopExists ↔ ∃! T : Z.X.tests.Q →ₗ[ℂ] (Z.diagram R.toDescentLaws).simultaneous,
      ∀ x e, (Z.main e).rows.Solves x ((T x).val (Z.top e)) := by
  constructor
  · intro ht
    have hd := Z.transferDomain_eq_top_iff.mpr ht
    let j := (LinearMap.id : Z.X.tests.Q →ₗ[ℂ] Z.X.tests.Q).codRestrict Z.transferDomain
      (fun _ => hd.symm ▸ Submodule.mem_top)
    refine ⟨(Z.domainTransfer R C).comp j, fun x e => Z.domainTransfer_solves R C (j x) e, ?_⟩
    intro S hS
    apply LinearMap.ext
    intro x
    exact Z.simultaneous_unique R (hS x) (Z.domainTransfer_solves R C (j x))
  · rintro ⟨T, hT, _⟩
    apply Z.transferDomain_eq_top_iff.mp
    apply top_unique
    intro x _ e
    exact ⟨_, hT x e⟩

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
