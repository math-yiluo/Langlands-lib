import Langlands.Stabilization.Global.DihedralRestriction
import Langlands.Stabilization.Global.DihedralValidation

/-! # Agreement of the split class comparison with the type (a) formulas -/


noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum
universe r u v w k z y

namespace Dihedral
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {E : Type}
  {B : HeckeSystem X E} {e : E} {c : Class X} {S : Finset (FinitePlace F)}
  {f : X.Level S}

/-- The three class evaluations on every product and every match at the
chosen datum, with the transfer coefficient of the class comparison. -/
def Pair.Agreement (P : Pair B e c) (I W : X.U.ClassParts X.D) (T : B.Classes)
    (R : PacketTest.{k,z} X S f) : Prop :=
  ∀ (h : R.Tests) (u : X.Level S) (hu : u.val = R.product.tensor h),
    let R' := R.atProduct h u hu
    let x := I (includeLevel u) c
    let y := W (includeLevel u) c
    x = R'.discrete ∧ x = (R'.unsigned + R'.signed) / 2 ∧ y = R'.unsigned / 2 ∧
    (∃ g, (B.M e).Matches (includeLevel u) g) ∧
    ∀ g, (B.M e).Matches (includeLevel u) g →
      let s := T e g P.first + T e g P.second
      s = 2 * R'.signed ∧ x = y + B.iota e * s

end Dihedral

open Dihedral HeckeDiagram in
/-- Obtain the split multiplicities and the class evaluations by restricting
one projector and using the signed comparison on the ordinary diagram. -/
def DihedralAgreementStatement : Prop :=
  DihedralValidationStatement.{r,u,v,w,k,z,y} → DihedralRestrictionStatement.{k,z} →
  ValidationLemmas.{r,u,v,w,k,z,y} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    (G : HeckeDiagram A) (H : G.Inputs) (i : Idx), (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    ∀ t : ℝ, 0 ≤ t →
    let X := G.X i
    let B := G.proper i
    let I := invariantClasses H i t
    ∃ (V : X.U.LevelParts X.D) (W : X.U.ClassParts X.D) (U : B.Levels) (T : B.Classes),
      Expands X.V ((G.C i).invariant t) (G.R i t) I ∧
      X.StableExpansion (G.residual i t) V W ∧
      (∀ d, (B.Y d).StableExpansion (G.lower i t d) (U d) (T d)) ∧
      B.ClassIdentity id (I - W) T ∧
      ∀ [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
        {e : ProperClass (A.site i).S} {c : Dihedral.Class X} (P : Pair B e c)
        {S : Finset (FinitePlace F)} (hS : X.V ⊆ S), P.Realized.{y} T S →
        ∀ (D : HeckeDiscrete X)
          {A₀ : Type v} [NormedAddCommGroup A₀] [InnerProductSpace ℝ A₀] [FiniteDimensional ℝ A₀]
          [MeasurableSpace A₀] [BorelSpace A₀] [Subsingleton A₀] {κ : Type w} (L : HeckeLevi X A₀ κ)
          [Fintype κ] [∀ j, Fintype (ProperLevi.RegularClass (L.family.levi j))],
          L.Ordinary → L.AtRadius (D.level S hS) t ((G.C i).invariant t) →
          L.EmptyProper (D.level S hS) ((D.level S hS).fibre (id ∘ classOf) t c) →
          D.Covers id t c → (∀ g, IsTraceClass (D.operator id t c g)) →
          CountedDiscreteSpectrum L.inductionData.hsmooth
            (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive) →
          ∀ {f : X.Level S} (R : PacketTest.{k,z} X S f) (p : R.places),
            R.RealProducts B e p → R.Calibrated → (∀ v x, R.σ v x = x) →
            (∀ v j, (R.rep v j).PreservesInner) →
            (∀ v, Pairwise (fun a b => ¬ (R.rep v a).hilbert.IsEquivalent (R.rep v b).hilbert)) →
            (∀ a : D.parts id t c, D.Visible S a.val → ∀ v, ∃ j, R.Occurs D a.val v j) →
            ∀ M : Dihedral.Restriction D t c, M.Translates R →
            P.SoleFibre T S ∧ B.iota e = 1 / 4 ∧ P.Agreement I W T R ∧
            ∃ l : D.parts id t c → Option R.Labels,
              (∀ a (b : R.Labels), l a = some b ↔ D.Visible S a.val ∧ ∀ v, R.Occurs D a.val v (b v)) ∧
              R.Counts D t c l R.multiplicity ∧ R.SignRule D t c l

end Langlands.Stabilization.Global
