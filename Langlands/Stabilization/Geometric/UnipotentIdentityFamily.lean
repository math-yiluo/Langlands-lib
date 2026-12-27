import Langlands.Stabilization.Geometric.UnipotentIdentityIntervals
import Langlands.Stabilization.Geometric.UnipotentExtensionClasses

/-! Simultaneous identity levels on a cofinite set of added finite places. -/

noncomputable section
open Filter Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {V : Finset (Place F)} {p : A.ζ.Part A.V}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace CoefficientSystem.Resolved.RawFamilies

variable (H : X.RawFamilies) (hl : UnipotentRawLiftsStatement.{u,v,w,r,u})
    (hf : UnipotentFactorizationStatement.{u,v,w,r,u})
    (hr : UnipotentRestrictionStatement.{u,v,w,r,u,u})

/-- Choose intervals on the domain of the ordinary expansions. Transfer
and extension classes may exclude further places separately. -/
structure IdentityFamily (V : Finset (Place F)) where
  hecke : X.HeckeRealization
  toral : ∀ {B a}, X.AtIdentity V B a → ∀ e, (B.C.proper.aux e).ToralImages
  original : ∀ {B a}, X.AtIdentity V B a → H.Original hl B
  levels : ∀ {B} (hb : B ∈ X.cases), B.V = V → B.G.LevelProduct (H.K hb)
  finite : ∀ {B a} (b : X.AtIdentity V B a) i, ((original b).L.L.levi i).M.G.FiniteLocalUnipotent
  allowed : ∀ {B a}, X.AtIdentity V B a → FinitePlace F → Prop
  almost : ∀ {B a} (b : X.AtIdentity V B a), ∀ᶠ q in cofinite, allowed b q
  interval : ∀ {B a} (b : X.AtIdentity V B a) (q : FinitePlace F), allowed b q →
    H.IntegralAt b.member (insert (Sum.inr q) V) →
    (∀ i, H.IntegralAt ((original b).L.member i) (insert (Sum.inr q) V)) →
    H.IdentityInterval hl hf hr b.member (original b) (insert (Sum.inr q) V)

namespace IdentityFamily

section

variable {H hl hf hr} (D : H.IdentityFamily hl hf hr V)
    (hi : UnipotentInductionStatement.{u,v,w,r}) (b : X.AtIdentity V A p) (q : FinitePlace F)

def Ready : Prop :=
  D.allowed b q ∧ H.IntegralAt b.member (insert (Sum.inr q) V) ∧
    ∀ i, H.IntegralAt ((D.original b).L.member i) (insert (Sum.inr q) V)

theorem almost_ready : ∀ᶠ v in cofinite, D.Ready b v := by
  have h := H.almost_integral_levis b.member (D.original b).L (D.levels b.member b.places)
    (fun i => D.levels _ (((D.original b).L.L.levi i).places.trans b.places))
  rw [b.places] at h
  exact (D.almost b).and h

def aux : A.IdentityAuxiliaries p :=
  (X.lowerFamilies b.member).identityAuxiliaries hi b.identity
    (fun e => (D.toral b e).preservesIdentity)

theorem down (e : A.C.proper.reps.Index) :
    X.AtIdentity V ((D.aux hi b).aux e) ((D.aux hi b).q e) :=
  ⟨X.auxiliary_mem b.member e,b.places,(D.aux hi b).unipotent e⟩

variable (h : D.Ready b q)

def level : StableLevel A p (insert (Sum.inr q) V) :=
  (D.interval b q h.1 h.2.1 h.2.2).level hi b.identity

theorem spherical : PlaceProjection.SphericalUnit A.Z (insert (Sum.inr q) V \ A.V)
    (H.K b.member) (D.level hi b q h).X.unit.val :=
  (D.interval b q h.1 h.2.1 h.2.2).spherical h.2.1

theorem inputs (ht : TransferRowsStatement.{u}) (hc : ConjugacyMeasureStatement.{u})
    (hb : UnipotentBoundedStatement.{u}) (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (hlb : UnipotentLabelEquivalenceStatement.{u}) (hcl : UnipotentClassStatement.{u})
    (hz : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hj : UnipotentIntegralProjectionStatement.{u,v,w,r,u})
    (hint : UnipotentInterpolationStatement.{u,u,u})
    (hcoord : UnipotentMeasureCoordinatesStatement.{u,v,w,r,u}) :
    (D.level hi b q h).IdentityInputs :=
  (D.interval b q h.1 h.2.1 h.2.2).inputs hi b.identity D.hecke ht hc (D.finite b)
    h.2.2 q (Finset.mem_insert_self ..) hb hm hlb hcl hz hj hint hcoord

/-- Take lower families and traces at the actual enlarged cases. -/
def source : (D.level hi b q h).Sources where
  full := X.lowerFamilies (D.interval b q h.1 h.2.1 h.2.2).full.member
  sub i := X.lowerFamilies ((D.interval b q h.1 h.2.1 h.2.2).sub i).member
  traces := ⟨D.hecke.hasTrace (D.interval b q h.1 h.2.1 h.2.2).full.member q
      (Finset.mem_insert_self ..), fun i =>
    D.hecke.hasTrace ((D.interval b q h.1 h.2.1 h.2.2).sub i).member q (Finset.mem_insert_self ..)⟩

variable (k : ∀ e, D.Ready (D.down hi b e) q)

def sources : (D.aux hi b).Sources (D.level hi b q h)
    (fun e => D.level hi (D.down hi b e) q (k e)) where
  base := D.source hi b q h
  aux e := D.source hi (D.down hi b e) q (k e)

/-- The comparison involves only the current level and its direct
auxiliaries. It is required before taking the nonzero coefficient support. -/
def Classes : Prop :=
  ∃ G : SourceGeometry X (D.sources hi b q h k), G.Columns q ∧
    ∀ c, Nonempty (G.ExtensionClasses q c)

def HasClasses : Prop :=
  ∀ {B a} (c : X.AtIdentity V B a), ∀ᶠ v in cofinite, ∀ (hc : D.Ready c v)
    (kc : ∀ e, D.Ready (D.down hi c e) v), D.Classes hi c v hc kc

/-- The witnesses retain the same place in every branch of the recursion. -/
inductive Good : ∀ {B a} (c : X.AtIdentity V B a), D.Ready c q → Prop where
  | mk {B a} {c : X.AtIdentity V B a} {hc : D.Ready c q}
    (kc : ∀ e, D.Ready (D.down hi c e) q)
    (below : ∀ e, Good (D.down hi c e) (kc e))
    (classes : D.Classes hi c q hc kc) : Good c hc

end

variable {H hl hf hr} {D : H.IdentityFamily hl hf hr V}
    {hi : UnipotentInductionStatement.{u,v,w,r}}

theorem HasClasses.common (U : D.HasClasses hi) (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (c : X.AtIdentity V A p) : ∀ᶠ v in cofinite, ∃ hc, D.Good hi v c hc := by
  suffices ∀ n, ∀ {B a} (d : X.AtIdentity V B a), B.G.inductionRank < n →
      ∀ᶠ v in cofinite, ∃ hd, D.Good hi v d hd from this _ c (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero =>
    intro B a d hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro B a d hn
    let := B.C.proper.reps.finite
    have he := eventually_all.mpr fun e => ih (D.down hi d e)
      (lt_of_lt_of_le ((hrec B.C).1 e) (Nat.le_of_lt_succ hn))
    filter_upwards [D.almost_ready d,U d,he] with v hd hv hk
    choose k hbelow using hk
    exact ⟨hd,.mk k hbelow (hv hd k)⟩

open SourceGeometry

/-- Form the return with all levels selected at this place, using the
extension classes only after the enlarged stable sources are known. -/
def goodPlace (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (c : X.AtIdentity V A p) {v : FinitePlace F} (hv : Sum.inr v ∉ V)
    {hc : D.Ready c v} (g : D.Good hi v c hc)
    (tests : ∀ {B a} (d : X.AtIdentity V B a) (hd : D.Ready d v),
      (D.level hi d v hd).IdentityInputs) : A.IdentityReturn v := by
  have eqV := c.places
  subst V
  refine {
    newPlace := hv
    contains := fun {B a} R => ∃ (d : X.AtIdentity A.V B a) (hd : D.Ready d v),
      D.Good hi v d hd ∧ R = D.level hi d v hd
    covers := ?_
    inputs := ?_
    closed := ?_
  }
  · intro a ha
    have eq := ha.unique c.identity
    subst a
    exact ⟨_,c,hc,g,rfl⟩
  · rintro B a _ ⟨d,hd,_,rfl⟩
    exact ⟨d.places,tests d hd⟩
  · rintro B a _ ⟨d,hd,gd,rfl⟩
    cases gd with
    | mk k below classes =>
      obtain ⟨G,J,T⟩ := classes
      let N := fun i => (T i).some
      exact ⟨D.aux hi d,fun e => D.level hi (D.down hi d e) v (k e),
        fun e => ⟨D.down hi d e,k e,below e,rfl⟩,
        fun hs hk => ⟨G.transport hrec hs hk J (rowsOfClasses N) (addedOfClasses N hrec)⟩⟩

theorem HasClasses.returns (U : D.HasClasses hi) (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (ha : A ∈ X.cases) (hv : A.V = V)
    (ht : TransferRowsStatement.{u}) (hc : ConjugacyMeasureStatement.{u})
    (hb : UnipotentBoundedStatement.{u}) (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (hlb : UnipotentLabelEquivalenceStatement.{u}) (hcl : UnipotentClassStatement.{u})
    (hz : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hj : UnipotentIntegralProjectionStatement.{u,v,w,r,u})
    (hint : UnipotentInterpolationStatement.{u,u,u})
    (hcoord : UnipotentMeasureCoordinatesStatement.{u,v,w,r,u}) :
    ∀ᶠ v : FinitePlace F in cofinite, Nonempty (A.IdentityReturn v) := by
  obtain ⟨a,ha'⟩ := (hi (A := A)).1.exists
  let c : X.AtIdentity V A a := ⟨ha,hv,ha'⟩
  have hout : ∀ᶠ v : FinitePlace F in cofinite, Sum.inr v ∉ V :=
    Sum.inr_injective.tendsto_cofinite.eventually V.finite_toSet.eventually_cofinite_notMem
  filter_upwards [U.common hrec c,hout] with v hg ho
  obtain ⟨hd,g⟩ := hg
  exact ⟨goodPlace hrec c ho g fun d h =>
    D.inputs hi d v h ht hc hb hm hlb hcl hz hj hint hcoord⟩

end IdentityFamily
end CoefficientSystem.Resolved.RawFamilies
end Langlands.Stabilization.Geometric
