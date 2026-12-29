import Langlands.Stabilization.Geometric.GlobalExtensionRows

/-! # Measured singleton comparisons at the representative flags -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Langlands.Stabilization.Geometric

open CoefficientCase UnramifiedLeviSystem

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {C : CoefficientSystem.{0,0,0,0} F} {X : C.Resolved}
    {U : UnramifiedLeviSystem.{0,0,0}}

namespace CoefficientCase.StableLevel

variable (R : StableLevel A p S)

def sourceLevi : R.SourceIndex → WithTop R.L.Index
  | .inl _ => ⊤
  | .inr ⟨i,_⟩ => i

/-- Use the arithmetic Levi and central character at the given index.
The distribution comparison is only required on spanning finite tests. -/
structure ArithmeticComparison (x : R.SourceIndex) (q : FinitePlace F)
    (U : UnramifiedLeviSystem.{0,0,0}) (a : U.Pair) (m : U.Datum a) where
  level : S = insert (Sum.inr q) A.V
  J : ArithmeticRow A (R.L.groupAt (R.sourceLevi x)) q U a m
  element : J.model.Y.endoClasses J.places
  classes : J.model.Y.classes J.places ≃ (R.indexRow x).classes
  measured : R.MeasuredAt element x classes
  orbital : ∀ k, J.model.Y.weighted J.model.top J.places k = (R.indexRow x).orbital (classes k)

structure Members (X : C.Resolved) : Prop where
  full : A ∈ X.cases
  sub : ∀ i, (R.L.levi i).M ∈ X.cases

variable {R} {x : R.SourceIndex}
    (P : X.RawFamilies) (h : R.Members X) (hc : ConjugacyMeasureStatement.{0})

namespace ArithmeticComparison

/-- Reindex the singleton comparison at a ramified product, where the
weighted identity at an unramified place is vacuous. -/
def omitted {a : U.Pair} {m : U.Datum a} (T : R.ArithmeticComparison x q U a m)
    (hr : ¬ T.J.M.IsUnramifiedAt T.J.D q) :
    RamifiedIntegral q (R.indexRow x).value := by
  have hfac := R.factor_at P h.full h.sub hc _ _ _ T.measured
  have make : ∀ (W : Finset T.J.model.Y.Place), W = {T.J.model.point T.J.outside} →
      ∀ (l : T.J.model.Y.endoClasses W)
        (e : T.J.model.Y.classes W ≃ (R.indexRow x).classes),
        (∀ k, T.J.model.Y.transferFactor W l k = (R.indexRow x).factor (e k)) →
        (∀ k, T.J.model.Y.weighted T.J.model.top W k = (R.indexRow x).orbital (e k)) →
        RamifiedIntegral q (R.indexRow x).value := by
    rintro _ rfl l e hf ho
    exact T.J.model.omittedIntegral T.J.outside R x hr l e hf ho
  exact make T.J.places (T.J.model.singleton T.J.outside) T.element T.classes hfac T.orbital

end ArithmeticComparison

variable (R) (q) (a : U.StableEntry)

/-- At the principal datum use the full subgroup, the identity element
and the stable label of the ordinary integral. -/
def OrdinaryAt (ha : U.QuasiSplit a.1) (x : R.SourceIndex) : Prop :=
  ∃ T : R.ArithmeticComparison x q U a.1 (U.trivial a.1 ha),
    T.J.D.datum.group = T.J.M.L.group ∧ T.J.D.datum.s = 1 ∧
    T.J.model.toDatum T.element = U.trivialClasses a.1 ha a.2

include P h hc in
theorem ordinary_at {ha : U.QuasiSplit a.1} (x : R.SourceIndex) (ho : R.OrdinaryAt q a ha x) :
    Nonempty (OrdinaryRow q a ha (R.indexRow x)) := by
  obtain ⟨T,_,_,hl⟩ := ho
  exact ⟨T.J.model.ordinary T.J.outside R x T.J.fundamental T.element hl T.classes
    (R.factor_at P h.full h.sub hc _ _ _ T.measured) T.orbital⟩

variable (J : U.Matching)

/-- At a proper Levi use the parameters of the actual stable weighted
integrals. Only the ordinary part of the recursion needs a measured test. -/
def ArithmeticAt : R.SourceIndex → Prop
  | .inl x => ∃ ha : U.QuasiSplit a.1 ∧ U.Unramified a.1,
      IsEmpty (U.Other a.1 ha.1) ∧ R.OrdinaryAt q a ha.1 (.inl x)
  | .inr ⟨i,x⟩ => ∃ W : R.X.StableParameters U, R.s = W.integral ∧
      ∃ c, W.entry i ((R.X.sub i).indexFactors x).2 = some c ∧ J.rel a c ∧
        ∀ hh : U.QuasiSplit c.1 ∧ U.Unramified c.1, R.OrdinaryAt q c hh.1 (.inr ⟨i,x⟩)

include P h hc in
theorem row_at (x : R.SourceIndex) (ht : R.ArithmeticAt q a J x) : R.RowAt q J a x := by
  rcases x with x | ⟨i,x⟩
  · obtain ⟨ha,he,ho⟩ := ht
    exact ⟨ha,he,R.ordinary_at q P h hc a _ ho⟩
  · obtain ⟨W,hw,c,he,hr,ho⟩ := ht
    exact ⟨W,hw,c,he,hr,fun hh => R.ordinary_at q P h hc c _ (ho hh)⟩

end CoefficientCase.StableLevel

namespace CoefficientCase.IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)
    (q : FinitePlace F) (J : U.Matching) (a : U.StableEntry)

def ArithmeticFlag : H.FlagIndex R K → Prop
  | .inl ⟨e,x⟩ => (K e).ArithmeticAt q a J x.val
  | .inr x => R.ArithmeticAt q a J x.val.val

theorem flagRow (P : X.RawFamilies) (h : R.Members X) (k : ∀ e, (K e).Members X)
    (hc : ConjugacyMeasureStatement.{0}) (x : H.FlagIndex R K)
    (ht : H.ArithmeticFlag R K q J a x) : H.FlagRow R K q J a x := by
  rcases x with ⟨e,x⟩ | x
  · exact (K e).row_at q P (k e) hc a J _ ht
  · exact R.row_at q P h hc a J _ ht

end CoefficientCase.IdentityAuxiliaries

namespace CoefficientSystem.Resolved.RawFamilies.IdentityFamily

variable {P : X.RawFamilies} {hl : UnipotentRawLiftsStatement.{0,0,0,0,0}}
    {hf : UnipotentFactorizationStatement.{0,0,0,0,0}}
    {hr : UnipotentRestrictionStatement.{0,0,0,0,0,0}}
    (D : P.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{0,0,0,0})

theorem members (c : X.AtIdentity S A p) (q : FinitePlace F) (h : D.Ready c q) :
    (D.level hi c q h).Members X := ⟨c.member,(D.original c).L.member⟩

variable (c : X.AtIdentity S A p) (v : FinitePlace F) (h : D.Ready c v)
    (k : ∀ e, D.Ready (D.down hi c e) v)
    {O : (D.aux hi c).OrbitPositions (D.level hi c v h)
      (fun e => D.level hi (D.down hi c e) v (k e))}
    {W : O.Blocks (D.sources hi c v h k) X} {b : O.E.Class}

/-- Apply the measured comparison at both kinds of representative flags,
using the actual families at the auxiliary cases. -/
def stableFlags (hc : ConjugacyMeasureStatement.{0}) (Z : W.ProductIntegrals v b)
    (identify : ∀ g : O.E.Over b, (O.E.pair b g).extensions.space ≃ Z.U.Ext Z.pair Z.datum)
    (J : Z.U.Matching) (ht : ∀ g (x : (O.E.pair b g).extensions.group) l,
      J.rel (Z.entry (identify g (O.E.pair b g).extensions.point) l)
        (Z.entry (identify g (x • (O.E.pair b g).extensions.point)) l))
    (hr : ∀ g l i, (D.aux hi c).ArithmeticFlag (D.level hi c v h)
      (fun e => D.level hi (D.down hi c e) v (k e)) v J
        (Z.entry (identify g (O.E.pair b g).extensions.point) l)
        (W.selection.geometry.flag ⟨⟨⟨b,l⟩,g⟩,i⟩)) :
    Z.StableFlags identify where
  comparison := J
  transport := ht
  rows g l i := (D.aux hi c).flagRow _ _ v J _ P (D.members hi c v h)
    (fun e => D.members hi (D.down hi c e) v (k e)) hc _ (hr g l i)

end CoefficientSystem.Resolved.RawFamilies.IdentityFamily
end Langlands.Stabilization.Geometric
