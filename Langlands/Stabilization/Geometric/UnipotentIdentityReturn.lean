import Langlands.Stabilization.Geometric.UnipotentIdentityContraction
import Langlands.Stabilization.Geometric.UnipotentGoodPlace

/-! Return from an added finite place on the identity parts alone. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange
attribute [local instance] OrbitalLevis.enumerate

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}

local instance (E : EllipticRepresentatives.{u,v,w,r} F) : Fintype E.Index :=
  letI := E.finite
  Fintype.ofFinite _

namespace CoefficientCase

/-- Coefficient support and test data used after selecting the identity
parts of the full group and the proper Levis. -/
structure StableLevel.IdentityInputs (R : StableLevel A p S) : Prop where
  identity : A.ζ.IsUnipotentPart A.V p
  full : R.X.full.C.EllipticInputs
  sub : ∀ i, (R.X.sub i).C.EllipticInputs
  products : R.X.full.ProductLaws R.Q.full ∧ ∀ i, (R.X.sub i).ProductLaws (R.Q.sub i)
  ordinary : Nonempty R.TestData
  stability : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs
  traces : R.X.full.HasHeckeTrace ∧ ∀ i, (R.X.sub i).HasHeckeTrace

namespace StableLevel.IdentityInputs

variable {R : StableLevel A p S} (D : R.IdentityInputs)

include D in
theorem occurrences (hraw : UnipotentReturnStatement.{u,u,u,u})
    (htest : UnipotentTestReturnStatement.{u,v,w,r,u,u,u}) :
    A.C.ellipticVector p =
      ∑ x : R.Q.Term, (R.Q.weight R.W x * R.Q.coeff x * R.Q.integral x) • R.Q.image x := by
  obtain ⟨T⟩ := D.ordinary
  rw [← R.Q.contracted_eq_products R.W D.products]
  exact R.Q.eq_contracted R.W D.identity D.full D.sub
    (htest R.X R.W p R.Q T.P (T.B.a T.B.G) T.Q (T.B.b T.B.G) (T.B.unit T.B.G T.B.G)
      (T.B.ind T.B.G T.B.G) T.U (fun i => T.B.b (T.B.sub i))
      (fun i => T.B.unit (T.B.sub i) T.B.G) (fun i => T.B.ind (T.B.sub i) T.B.G)
      D.identity D.full D.sub T.original T.full T.sub (T.B.relation hraw)
      T.support T.induced T.tensor T.constantTerm)

include D in
theorem sources (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hrange : CoefficientRangeStatement.{u,v,w,r})
    (hvan : UnipotentVanishingStatement.{u,v,w,r,v,w,r,v,w,r,u})
    (hhecke : HeckeCoefficientComparisonStatement.{u,v,w,r})
    (q : FinitePlace F) (hq : Sum.inr q ∈ S) : ∀ x, R.Q.StableSource x := by
  rintro (x | ⟨i,x⟩)
  · exact R.X.full.stableSource_of_comparison D.full hrec
      (D.traces.1.comparison hrec hrange hvan hhecke q hq) R.Q.full_unip x
  · exact (R.X.sub i).stableSource_of_comparison (D.sub i) hrec
      ((D.traces.2 i).comparison hrec hrange hvan hhecke q hq) (R.Q.sub_unip i) x

end StableLevel.IdentityInputs

/-- The common enlargement is retained while passing to the proper
auxiliaries. Transport may use the stable source conclusions. -/
structure IdentityReturn (A : CoefficientCase.{u,v,w,r} F) (q : FinitePlace F) where
  newPlace : Sum.inr q ∉ A.V
  contains : ∀ {B : CoefficientCase.{u,v,w,r} F} {p : B.ζ.Part B.V},
    StableLevel B p (insert (Sum.inr q) A.V) → Prop
  covers : ∀ p, A.ζ.IsUnipotentPart A.V p →
    ∃ R : StableLevel A p (insert (Sum.inr q) A.V), contains R
  inputs : ∀ {B : CoefficientCase.{u,v,w,r} F} {p : B.ζ.Part B.V}
    (R : StableLevel B p (insert (Sum.inr q) A.V)), contains R → B.V = A.V ∧ R.IdentityInputs
  closed : ∀ {B : CoefficientCase.{u,v,w,r} F} {p : B.ζ.Part B.V}
    (R : StableLevel B p (insert (Sum.inr q) A.V)), contains R →
    ∃ (H : B.IdentityAuxiliaries p)
      (K : ∀ e, StableLevel (H.aux e) (H.q e) (insert (Sum.inr q) A.V)),
      (∀ e, contains (K e)) ∧ ((∀ x, R.Q.StableSource x) →
        (∀ e x, (K e).Q.StableSource x) → Nonempty (H.Transport R K q))

namespace IdentityReturn

variable {q : FinitePlace F} (D : A.IdentityReturn q)
    (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hrange : CoefficientRangeStatement.{u,v,w,r})
    (hvan : UnipotentVanishingStatement.{u,v,w,r,v,w,r,v,w,r,u})
    (hhecke : HeckeCoefficientComparisonStatement.{u,v,w,r})
    (hraw : UnipotentReturnStatement.{u,u,u,u})
    (htest : UnipotentTestReturnStatement.{u,v,w,r,u,u,u})
    (hweyl : LeviRearrangementStatement.{u,u,u,u})
    (hsingle : UnramifiedLeviSingleStatement.{u,u,u})

include D hrec hrange hvan hhecke hraw htest hweyl hsingle

theorem vector_eq {B : CoefficientCase.{u,v,w,r} F} {a : B.ζ.Part B.V}
    (R : StableLevel B a (insert (Sum.inr q) A.V)) (hR : D.contains R) :
    B.C.ellipticVector a = B.C.properSum elliptic a + R.contribution := by
  have hs {E : CoefficientCase.{u,v,w,r} F} {b : E.ζ.Part E.V}
      (T : StableLevel E b (insert (Sum.inr q) A.V)) (h : D.contains T) :=
    (D.inputs T h).2.sources hrec hrange hvan hhecke q (Finset.mem_insert_self ..)
  suffices ∀ n, ∀ {E : CoefficientCase.{u,v,w,r} F} {b : E.ζ.Part E.V}
      (T : StableLevel E b (insert (Sum.inr q) A.V)), D.contains T → E.G.inductionRank < n →
        E.C.ellipticVector b = E.C.properSum elliptic b + T.contribution from
    this _ R hR (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero =>
    intro E b T hT hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro E b T hT hn
    obtain ⟨H,K,hK,transport⟩ := D.closed T hT
    have hbase := hs T hT
    have haux := fun e => hs (K e) (hK e)
    obtain ⟨P⟩ := transport hbase haux
    let I := P.reindexing hweyl hsingle
    have hsmall (e) : H.residual e = (K e).stableVector := by
      have hl : (H.aux e).G.inductionRank < E.G.inductionRank := (hrec E.C).1 e
      have he := ih (K e) (hK e) (lt_of_lt_of_le hl (Nat.le_of_lt_succ hn))
      have hq : (H.aux e).G.toMultipleGroup.IsQuasiSplit := (E.C.proper.aux e).quasiSplit
      rw [(K e).contribution_eq hq,add_comm] at he
      exact sub_eq_iff_eq_add.mpr he
    rw [(D.inputs T hT).2.occurrences hraw htest, ← H.sum_flags T K hsmall]
    exact I.P.sum_eq I.counts I.integrals (I.matches_of_stable hbase haux)

theorem unipotentComparison (hspan : A.G.toMultipleGroup.IsQuasiSplit → A.D.StableSpan) :
    A.C.UnipotentComparison := by
  have h : A.C.UnipotentResidual := by
    intro b hb f hf
    obtain ⟨T,hT⟩ := D.covers b hb
    have ht := (D.inputs T hT).2
    rw [D.vector_eq hrec hrange hvan hhecke hraw htest hweyl hsingle T hT]
    change (A.C.properSum elliptic b).val f + T.contribution.val f = _
    rw [T.contribution_apply ht.stability
      (ht.sources hrec hrange hvan hhecke q (Finset.mem_insert_self ..)) f hf,add_zero]
  exact h.unipotentComparison hspan

end IdentityReturn
end CoefficientCase
end Langlands.Stabilization.Geometric
