import Langlands.Stabilization.Descent.DescentStrict
import Langlands.Stabilization.Descent.NonstandardSubstitution

/-! # The boundary of the nonstandard substitutions in VII.5.9 -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Descent

open Global StableParameters GeometricCoefficients Endoscopy.Nonstandard
open Nonstandard Nonstandard.Bound DescentRank DescentStrict

universe u

namespace DescentRank

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A : Input F V} {G B : Pinned F}

/-- The exclusive upper endpoint for applications of VI.5.6 in VI.5.8. -/
def limit (X : Triplet F) : ℕ :=
  if X.QuasiSplitInner then 0 else if X.Particular then X.dimSC else X.dimSC + 1

/-- A component filling the entire dimension budget, with the full
folding and the torus coordinate of the given parameter. -/
def Maximal (P : A.Parameters) (p : Pair P.source) (T : Triple G B) : Prop :=
  ∃ (i : Vertex B) (k : Kind) (R : Reduction i),
    Profile (scales T i) k ∧ Fits k R.host R.copies ∧
    R.Saturated k A.X.dimSC ∧ Folding A.X R.host ∧ Marked p

end DescentRank

/-- Identify all possible maximal terms and substitute on the remaining
rows, respecting the order of the three kinds of hosts. -/
def DescentRankSubstitutionStatement : Prop :=
  DescentRankStatement → NonstandardBoundStatement → DescentStrictStatement →
  NonstandardSubstitutionStatement.{u} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    (P : A.Parameters) (p : Pair P.source),
    (∀ {G B : Pinned F} (T : Triple G B), Geometry P p T →
      (0 < A.X.dimSC → (inductionBound T = A.X.dimSC ↔ Maximal P p T) ∧
        (Maximal P p T → p.classOf ∈ P.exceptional)) ∧
      (inductionBound T < limit A.X ↔ ¬ A.X.QuasiSplitInner ∧
        (A.X.Particular → 0 < A.X.dimSC ∧ ¬ Maximal P p T))) ∧
    ∀ (M : Presentations.{u}) (J : Type) [Fintype J] (r : J → M.Row V) (c : J → ℂ),
      M.Below (limit A.X) →
      (∀ j, Geometry P p (r j).T ∧ ¬ A.X.QuasiSplitInner ∧
        (A.X.Particular → 0 < A.X.dimSC ∧
          (p.classOf ∉ P.exceptional ∨ ¬ Maximal P p (r j).T))) →
      (∀ j, inductionBound (r j).T < limit A.X) ∧
      (∀ j, (r j).second = (r j).first) ∧
      ∑ j, c j * (r j).second = ∑ j, c j * (r j).first

end Langlands.Stabilization.Descent
