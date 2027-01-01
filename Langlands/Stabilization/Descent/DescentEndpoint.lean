import Langlands.Stabilization.Descent.DescentRankSubstitution
import Langlands.Stabilization.Descent.DescentCorrection
import Langlands.Stabilization.Descent.NonstandardScalarIdentity

/-! # The two cost bounds in the weighted descent identity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent

open Langlands.Global GeometricCoefficients StableParameters DescentRefinement DescentMarking
open DescentIndividual DescentAssembly DescentCorrection DescentComparison DescentRank
open Endoscopy.Nonstandard Nonstandard
open scoped Classical

universe u v w z s

namespace DescentEndpoint

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A : Input F V} {G D : Pinned F}

/-- For the hosts treated after the comparison at their own dimension,
only the numerical upper bound is required. -/
def Range (P : A.Parameters) (p : Pair P.source) (T : Triple G D) : Prop :=
  (A.X.Particular → 0 < A.X.dimSC ∧ DescentStrict.Geometry P p T) ∧
  (¬ A.X.Particular → inductionBound T ≤ A.X.dimSC)

/-- The identity case of III.6.1 in common pinned, measured coordinates. -/
inductive Diagonal : ∀ {G H : Pinned F} {T : Triple G H}, Presentation.{s} T V → Prop where
  | common {G : Pinned F} {T : Triple G G} (C : SelfComparison.{s} T V)
      (fixed : ∀ y, T.j.push y = y) : Diagonal C.presentation

variable {E : Expansion.{u} F V} {L : E.Torus} {p : Pair E.C}

/-- Comparisons on the actual germ pairs occurring in the transfer sum. -/
def Rows (B : Data.{u,v,w,z} L p) (f : (E.S.input E.i).ordinary.Q)
    (M : Presentations.{s}) (Q : M.Row V → Prop) : Prop :=
  ∀ h (t : L.J p B.Y B.π h), ∃ (r : M.Row V) (a : Product B.Y h r),
    Q r ∧ Covering B f h t.val r ∧ a.Laws (fun x => B.rows h x t)

/-- The source stabilizer occurs twice with a positive power in the
unadjusted contribution. Remove both powers before summing. -/
def adjusted (L : E.Torus) (p : Pair E.C) (t : L.Triple p) (f : (E.S.input E.i).ordinary.Q) : ℂ :=
  ((order L p t : ℂ)^2)⁻¹ * L.contribution p t f

end DescentEndpoint

open DescentEndpoint

/-- Direct or inductive comparison of the germ pairs, followed by MW VII.5.8 (4)
through VII.5.9 (2) with the component correction. -/
def DescentEndpointStatement : Prop :=
  (NonstandardScalarIdentityStatement.{s} → NonstandardSubstitutionStatement.{s} →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
      (M : Presentations.{s}) (r : M.Row V), Diagonal r.model → r.second = r.first) ∧
  (DescentRankStatement → NonstandardBoundStatement → DescentStrictStatement →
    NonstandardSubstitutionStatement.{s} → DescentRankSubstitutionStatement.{s} →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
      (P : A.Parameters) (p : Pair P.source), ¬ A.X.QuasiSplitInner → p.classOf ∉ P.exceptional →
      ∀ (M : Presentations.{s}), M.Below (limit A.X) → ∀ (r : M.Row V), Range P p r.T →
        inductionBound r.T < limit A.X ∧ r.second = r.first) ∧
  (DescentComponentsStatement → DescentFixedStatement → DescentXiStatement.{u} →
    DescentXiLiftStatement → DescentScalarStatement.{u,v,w,s} →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
      (E : Expansion.{u} F V) (L : E.Torus) (p : Pair E.C) (M : Presentations.{s})
      (B : Data.{u,v,w,z} L p) (f : (E.S.input E.i).ordinary.Q),
      (∀ h (t : L.J p B.Y B.π h) (r : M.Row V), r.second = r.first →
        Covering B f h t.val r → adjusted L p t.val f = B.Y.C * Nat.card (B.Y.o h).weyl * r.first) ∧
      (Rows B f M (fun r => r.second = r.first) → ∀ [∀ t, Fintype (L.admissible p t)],
        (∀ h, ∑ t : L.J p B.Y B.π h, adjusted L p t.val f = B.Y.localSum h) ∧
        (L.refined p = ∑ h, L.partialSum p B.Y B.π h →
          L.refined p f - excess L p f = (weight (E.H E.i) p)⁻¹ * ∑ h, B.Y.localSum h)))

end Langlands.Stabilization.Descent
