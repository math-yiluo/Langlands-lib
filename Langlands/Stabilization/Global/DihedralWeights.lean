import Langlands.Stabilization.Global.DihedralSelfTwist

/-! # The split stable and torus weights on a real dihedral fibre -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical MatrixGroups
open Langlands.Global Langlands.Endoscopy.EllipticSL2 MeasureTheory
open Langlands.Endoscopy.EllipticSL2.RealSheets
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum
universe w u k z
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

namespace Dihedral
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {D : Type}
  {B : HeckeSystem X D} {e : D} {c : Class X}
  {S : Finset (FinitePlace F)} {f : X.Level S}

namespace PacketTest
variable (R : PacketTest.{k,z} X S f)

/-- Retain the labels and actions on a variable product of local tests. -/
def atProduct (h : R.Tests) (u : X.Level S) (hu : u.val = R.product.tensor h) :
    PacketTest.{k,z} X S u where
  places := R.places
  infinity := R.infinity
  finite := R.finite
  σ := R.σ
  product := R.product
  level := R.level
  test := h
  decomposes := hu
  volume := R.volume
  label := R.label
  rep := R.rep
  irreducible := R.irreducible
  sign := R.sign
  square := R.square

/-- One real identification, closed under reflection, with the geometric
factorization for each choice of the other local tests. -/
def RealProducts (B : HeckeSystem X D) (e : D) (v : R.places) : Prop :=
  ∃ (α : PlaceGroupPoints F X.G v.val ≃ₜ* SL(2, ℝ))
    (J : X.D.localTests R.σ v.val →ₗ[ℂ] groupTests),
    R.RealSelfTwist v α ∧ (∀ p x, (J p).val (α x) = p.val x) ∧
    (∀ p, ∃ q, J q = realReflection (J p)) ∧
    ∀ (h : R.Tests) (u : X.Level S) (hu : u.val = R.product.tensor h),
      ∃ (_ : MeasurableSpace (SL(2, ℝ))) (_ : BorelSpace (SL(2, ℝ)))
        (dg : Measure (SL(2, ℝ))) (_ : dg.IsHaarMeasure) (d : ℝ) (_ : Fact (¬ IsSquare d))
        (_ : MeasurableSpace (Torus d)) (_ : BorelSpace (Torus d)) (dt : Measure (Torus d))
        (_ : dt.IsHaarMeasure) (a t : ℝˣ), (R.atProduct h u hu).RealFactor B e v dg dt a t J

/-- Separate the stable class using weights on all products. -/
def StableWeights (W : X.U.ClassParts X.D) (c : Class X) (y : R.Labels → ℂ) : Prop :=
  ∀ (h : R.Tests) (u : X.Level S), u.val = R.product.tensor h →
    W (includeLevel u) c = ∑ b, y b * R.productTrace b h

end PacketTest

/-- The sum over the two inverse characters, for every matching test. -/
def Pair.TorusWeights (P : Pair B e c) (T : B.Classes) (R : PacketTest.{k,z} X S f)
    (s : R.Labels → ℂ) : Prop :=
  ∀ (h : R.Tests) (u : X.Level S), u.val = R.product.tensor h →
    ∀ g, (B.M e).Matches (includeLevel u) g →
      T e g P.first + T e g P.second = ∑ b, s b * R.productTrace b h

/-- Recover both weights in the comparison and test the multiplicity formula. -/
def Pair.Weights (P : Pair B e c) (W : X.U.ClassParts X.D) (T : B.Classes)
    (R : PacketTest.{k,z} X S f) (v : R.places) (m : R.Labels → ℕ) : Prop :=
  B.iota e = 1 / 4 ∧ ∃ τ : Equiv.Perm (R.label v),
    let r := R.relabel v τ
    Function.Involutive r ∧ (∀ b, R.globalSign (r b) = -R.globalSign b) ∧
    (∀ y, R.StableWeights W c y ↔ ∀ b, y b = ((m b : ℂ) + m (r b)) / 2) ∧
    (∀ s, P.TorusWeights T R s ↔ ∀ b, s b = 2 * ((m b : ℂ) - m (r b))) ∧
    (m = R.multiplicity ↔ R.StableWeights W c (fun _ => 1 / 2) ∧
      P.TorusWeights T R (fun b => 2 * R.globalSign b))

end Dihedral

open Dihedral HeckeDiagram in
/-- In the ordinary recursion recover the stable and torus coefficients
from the discrete multiplicities in opposite sign spaces. -/
def DihedralWeightsStatement : Prop :=
  DihedralComparisonStatement.{w,u,k,z} → DihedralReflectionStatement.{k,z} →
  DihedralSelfTwistStatement.{k,z} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{w,u} F Idx}
    (D : HeckeDiagram A) (H : D.Inputs) (i : Idx), (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    ∀ t : ℝ, 0 ≤ t →
    let X := D.X i
    let B := D.proper i
    let I := invariantClasses H i t
    ∃ (V : X.U.LevelParts X.D) (W : X.U.ClassParts X.D) (U : B.Levels) (T : B.Classes),
      Expands X.V ((D.C i).invariant t) (D.R i t) I ∧
      X.StableExpansion (D.residual i t) V W ∧
      (∀ d, (B.Y d).StableExpansion (D.lower i t d) (U d) (T d)) ∧
      B.ClassIdentity id (I - W) T ∧
      ∀ {e : ProperClass (A.site i).S} {c : Dihedral.Class X} (P : Pair B e c)
        {S : Finset (FinitePlace F)}, X.V ⊆ S → P.SoleFibre T S →
        ∀ {f : X.Level S} (R : PacketTest.{k,z} X S f) (v : R.places),
          R.Separates → R.RealProducts B e v → ∀ m, R.Presents I c m → P.Weights W T R v m

end Langlands.Stabilization.Global
