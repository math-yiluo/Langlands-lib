import Langlands.Stabilization.Global.DihedralComparison
import Langlands.Stabilization.Global.HeckeFiniteMultiplicity
import Langlands.Stabilization.Global.HeckeSplit

/-! # The actual isotypic multiplicities in the split dihedral check -/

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
universe r u v w k z

namespace Dihedral.PacketTest
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {S : Finset (FinitePlace F)} {f : X.Level S}
  (R : PacketTest.{k,z} X S f) (D : HeckeDiscrete X) (t : ℝ) (c : Dihedral.Class X)
  (l : D.parts id t c → Option R.Labels)

/-- Single-copy factorization on products. An unlabelled part has zero
character on all these products. -/
def CopyProducts : Prop :=
  ∀ (a : D.parts id t c) (h : R.Tests) (u : X.Level S), u.val = R.product.tensor h →
    D.character a.val (includeLevel u) = match l a with
      | none => 0
      | some b => R.productTrace b h

/-- Sum the dimensions of the multiplicity spaces of the parts at each tuple. -/
def Counts (m : R.Labels → ℕ) : Prop :=
  ∀ b, ∃ L : Finset (D.parts id t c), (∀ a, a ∈ L ↔ l a = some b) ∧
    m b = ∑ a ∈ L, D.mult a.val

/-- For positive sign there is exactly one part and it has multiplicity one.
For negative sign there is no part. -/
def SignRule : Prop :=
  ∀ b, if R.globalSign b = 1 then
    ∃ a : D.parts id t c, D.mult a.val = 1 ∧ ∀ a', l a' = some b ↔ a' = a
  else ∀ a, l a ≠ some b

end Dihedral.PacketTest

open Dihedral HeckeDiagram in
/-- With no proper selected induction and with single-copy factorization,
the coefficients at the given level count the actual isotypic copies. -/
def DihedralMultiplicityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    (G : HeckeDiagram A) (H : G.Inputs) (i : Idx) (t : ℝ), 0 ≤ t →
    let X := G.X i
    ∀ [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
      (D : HeckeDiscrete X) (c : Dihedral.Class X) (S : Finset (FinitePlace F)) (hS : X.V ⊆ S)
      {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V] [Subsingleton V] {κ : Type w} (L : HeckeLevi X V κ)
      [Fintype κ] [∀ j, Fintype (ProperLevi.RegularClass (L.family.levi j))],
      L.Ordinary → L.AtRadius (D.level S hS) t ((G.C i).invariant t) →
      L.EmptyProper (D.level S hS) ((D.level S hS).fibre (id ∘ classOf) t c) →
      D.Covers id t c → (∀ g, IsTraceClass (D.operator id t c g)) →
      CountedDiscreteSpectrum L.inductionData.hsmooth
        (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive) →
      ∀ {f : X.Level S} (R : PacketTest.{k,z} X S f) (l : D.parts id t c → Option R.Labels),
        R.Separates → R.CopyProducts D t c l →
        ∃ m, R.Counts D t c l m ∧ R.Presents (invariantClasses H i t) c m ∧
          (∀ n, R.Presents (invariantClasses H i t) c n ↔ n = m) ∧
          (m = R.multiplicity ↔ R.SignRule D t c l)

end Langlands.Stabilization.Global
