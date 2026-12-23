import Langlands.Stabilization.Global.HeckeRegroup
import Langlands.Stabilization.Global.HeckeSplit

/-! # From selected twisted terms to a semi-finite trace at one radius -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup

universe u k v w

namespace HeckeLevi

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type k} (H : HeckeLevi X A κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  {V : Finset (FinitePlace F)} (J : HeckeJoint X V)
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}

/-- The trace formula comparison on individual pairs. The spherical
characters are identified by their actual values on the away group. -/
structure PairTrace (S : AdelicSpectrum.{v,w} J.twist K ram I)
    (d : I → ℂ) (f : X.Level V) (φ : J.twist.Test) where
  test : φ.val = f.val
  good : ram ⊆ V
  level : K.L = X.U.K
  unit : IsUnitOff K.L V φ.val
  character : J.pairs → K.Character V
  label : ∀ a, heckeLabel J.twist.smooth V (K.away V) (a.val.1, character a) = J.label a
  joint : ∀ a, H.joint J f a = S.trace (S.part d V a.val.1 (character a)) φ
  outside : ∀ ν c, (¬ ∃ a : J.pairs, a.val.1 = ν ∧ character a = c) →
    S.trace (S.part d V ν c) φ = 0

end HeckeLevi

/-- Group the selected height-zero coefficients by the infinitesimal
character and then sum the characters of the given imaginary size. -/
def HeckePairSumStatement : Prop :=
  FixedRadiusStatement.{u,0,k} → HeckeRegroupStatement.{v,w} →
  AdelicUnitSumStatement.{v,w} → AdelicLevelSumStatement.{v,w,0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type k} (H : HeckeLevi X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
    {V : Finset (FinitePlace F)} (J : HeckeJoint X V)
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} J.twist K ram I) (d : I → ℂ), S.IsSemiFinite J.norms d →
    ∀ (f : X.Level V) (φ : J.twist.Test), H.PairTrace J S d f φ →
    ∀ (t : ℝ) (L : X.D.space →ₗ[ℂ] ℂ), H.AtRadius J t L →
      HasSum (fun a : {a : J.pairs // J.radius a = t} => H.joint J f a.val)
        (piece S J.norms d t φ) ∧
      HasSum (fun ν : Shell J.norms t => ∑' c, S.trace (S.part d V ν.val c) φ)
        (L (includeLevel f)) ∧
      L (includeLevel f) = piece S J.norms d t φ

end Langlands.Stabilization.Global
