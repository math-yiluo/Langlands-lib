import Langlands.Stabilization.Global.DihedralFibre
import Langlands.Stabilization.Global.DihedralProducts
import Langlands.Stabilization.Global.DihedralSeparation
import Langlands.Stabilization.Global.DihedralWeights

/-! # A single signed test for the split type (a) comparison -/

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

/-- Results on the ordinary class expansion, the quadratic fibre, the local
factors of a discrete copy, and the action of reflection. -/
structure ValidationLemmas : Prop where
  fibre : DihedralFibreStatement.{y}
  split : DihedralMultiplicityStatement.{r,u,v,w,k,z}
  products : DihedralProductsStatement.{k,z}
  copy : HeckeSphericalCopyStatement.{0}
  individual : HeckeIndividualFactorsStatement.{0,z}
  haar : HeckeOutsideHaarStatement
  spherical : HeckeSphericalTensorStatement.{0,z}
  pure : HeckePureTensorsStatement.{0,z}
  separation : DihedralSeparationStatement.{k,z}
  separate : HeckeSeparationStatement
  nonzero : HeckeNonzeroStatement.{z}
  localNonzero : HeckeLocalNonzeroStatement.{z}
  correlation : HeckeCorrelationStatement
  localProducts : HeckeLocalProductsStatement.{z}
  interpolation : DihedralInterpolationStatement.{k,z}
  weights : DihedralWeightsStatement.{r,u,k,z}
  comparison : DihedralComparisonStatement.{r,u,k,z}
  reflection : DihedralReflectionStatement.{k,z}
  twist : DihedralSelfTwistStatement.{k,z}

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {E : Type}
  {B : HeckeSystem X E} {e : E} {c : Class X} {S : Finset (FinitePlace F)}
  {f : X.Level S} (P : Pair B e c) (T : B.Classes)

/-- Quadratic coordinates with compatible Galois characters for the given
pair and all contributing classes over the same unramified class. -/
def Pair.Realized (S : Finset (FinitePlace F)) : Prop :=
  ∃ Q : QuadraticCoordinates B S, e ∈ B.active S ∧ Q.field e = P.E ∧
    ∃ (K : Type y) (_ : Field K) (_ : TopologicalSpace K) (_ : IsTopologicalRing K)
      (_ : T2Space K) (emb : K →+* ℂ) (χ : Field.absoluteGaloisGroup F → Kˣ),
      CharacterOn P.E χ ∧ Q.Reads emb e P.first χ ∧ Q.Reads emb e P.second χ⁻¹ ∧
      ∀ d ∈ B.active S, ∀ a, (B.M d).T.Related a c → (∃ h, T d h a ≠ 0) →
        ∃ ψ, CharacterOn (Q.field d) ψ ∧ Q.Reads emb d a ψ

variable (R : PacketTest.{k,z} X S f)

/-- The sharp upper bound for the torus sum on a signed test. -/
def PacketTest.bound (m : R.Labels → ℕ) : ℝ :=
  2 * ∑ b, (m b : ℝ) ^ 2 + Fintype.card R.Labels

/-- The product test is signed at every place. Equality at the upper bound
for any matching test is equivalent to the type (a) rule for actual parts. -/
def Pair.SignedTest [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeDiscrete X) (t : ℝ) (l : D.parts id t c → Option R.Labels) (m : R.Labels → ℕ) : Prop :=
  ∃ (h : R.Tests) (u : X.Level S), u.val = R.product.tensor h ∧
    (∀ v j, R.localTrace v j (h v) = R.sign v j) ∧
    (∃ g, (B.M e).Matches (includeLevel u) g) ∧
    ∀ g, (B.M e).Matches (includeLevel u) g →
      let s := T e g P.first + T e g P.second
      s = 4 * ∑ b, (m b : ℂ) * R.globalSign b ∧
      s.re ≤ R.bound m ∧ (s.re = R.bound m ↔ R.SignRule D t c l)

end Dihedral

open Dihedral HeckeDiagram in
/-- Compare the ordinary class expansion on split SL₂ with the split type
(a) formula using one test and the second moment of actual multiplicities. -/
def DihedralValidationStatement : Prop :=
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
            P.SoleFibre T S ∧ B.iota e = 1 / 4 ∧
            ∃ (l : D.parts id t c → Option R.Labels) (m : R.Labels → ℕ),
              (∀ a (b : R.Labels), l a = some b ↔ D.Visible S a.val ∧ ∀ v, R.Occurs D a.val v (b v)) ∧
              R.Counts D t c l m ∧ R.Presents I c m ∧ P.Weights W T R p m ∧
              P.SignedTest T R D t l m ∧ (R.SignRule D t c l ↔ m = R.multiplicity) ∧
              (R.SignRule D t c l ↔ R.StableWeights W c (fun _ => 1 / 2) ∧
                P.TorusWeights T R (fun b => 2 * R.globalSign b))

end Langlands.Stabilization.Global
