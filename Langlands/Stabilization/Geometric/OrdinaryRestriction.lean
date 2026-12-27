import Langlands.Stabilization.Descent.CoefficientEquations
import Langlands.Stabilization.Geometric.GeometricCorollary

/-! # Restriction of the ordinary geometric expansion to an MW class -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u

namespace Langlands.Stabilization

open Langlands.Stabilization.Geometric GeometricRange

namespace Geometric.CoefficientCase

variable {F : Type} [Field F] [NumberField F] (A : CoefficientCase.{0,0,0,0} F)

/-- The ordinary residual on a finite set of stable semisimple parts. -/
def residualOn (P : Finset (A.ζ.Part A.V)) (t : A.T.space) : ℂ :=
  ∑ p ∈ P, (A.C.invariantBlocks orbital p - A.C.properSum orbital p).val t

/-- Evaluation of an auxiliary test on one pair, extended by zero at other data. -/
def auxiliaryAt (e : A.C.proper.reps.Index) (g : (A.C.proper.aux e).tests.space)
    (x : A.C.proper.Pair) : ℂ :=
  if h : e = x.1 then
    (A.C.proper.aux x.1).basis.endoscopic x.2.val
      (cast (congrArg (fun i => ↥(A.C.proper.aux i).tests.space) h) g)
  else 0

end Geometric.CoefficientCase

namespace Descent.GeometricCoefficients.System

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (S : System.{u} F V) (i : S.Inner)

/-- The lift used by the recursion for the proper datum `j`. -/
def lowerTest (j : (S.family i.val).J) (f : (S.input i.val).ordinary.Q) :
    (S.input (S.child i.val j).val).ordinary.Q :=
  (S.input (S.child i.val j).val).lift.val (((S.family i.val).term j).transfer f)

/-- Inputs for restriction from an ordinary case at an enlarged level to one
class at `V`. The lower expansion concerns the child alone on arbitrary tests,
before any transfer to the parent or multiplication by the endoscopic weight. -/
structure OrdinaryRestriction (O : (S.input i.val).Class)
    (A : CoefficientCase.{0,0,0,0} F) (P : Finset (A.ζ.Part A.V))
    (f : (S.input i.val).ordinary.Q) (t : A.T.space) where
  invariant : (S.input i.val).invariant O f = ∑ p ∈ P, (A.C.invariantBlocks orbital p).val t
  σ : (S.family i.val).J ↪ A.C.proper.reps.Index
  weight : ∀ j, Coefficient.mwCoefficient ((S.family i.val).term j).globalData =
    (A.C.proper.aux (σ j)).weight
  extend : ∀ j, (S.input (S.child i.val j).val).ordinary.Q →ₗ[ℂ]
    (A.C.proper.aux (σ j)).tests.space
  lower : ∀ j g, ((S.family i.val).term j).unionSum (S.SA (S.child i.val j)) O g =
    ∑ p ∈ P, ∑ x ∈ (A.C.lowerFibre orbital p).support,
      A.C.lowerFibre orbital p x * A.auxiliaryAt (σ j) (extend j g) x.val.1
  transfer : ∀ j, (A.C.proper.aux (σ j)).Match t (extend j (S.lowerTest i j f))
  ramified : ∀ e, e ∉ Set.range σ → ∀ d δ,
    (A.C.proper.aux e).image d = some δ → A.D.endoscopic δ t = 0

end Descent.GeometricCoefficients.System

open Descent.GeometricCoefficients

/-- The ordinary expansion of the recursive distribution on one class, and
its comparison for extensions with the same stable orbital integrals. -/
def OrdinaryRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (S : System.{u} F V) (A : CoefficientCase.{0,0,0,0} F), A.C.proper.Matches →
    ∀ (P : Finset (A.ζ.Part A.V)) (i : S.Inner) (O : (S.input i.val).Class)
      (f : (S.input i.val).ordinary.Q) (t : A.T.space),
      S.OrdinaryRestriction i O A P f t →
      S.SA i O f = A.residualOn P t ∧
      (A.G.toMultipleGroup.IsQuasiSplit → (∀ p ∈ P, OrbitalLevis.PartComparison A p) →
        ∀ (j : S.Inner) (R : (S.input j.val).Class)
          (g : (S.input j.val).ordinary.Q) (t' : A.T.space),
          S.OrdinaryRestriction j R A P g t' → t - t' ∈ A.D.stablyNull →
          S.SA i O f = S.SA j R g)

end Langlands.Stabilization
