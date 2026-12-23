import Langlands.Stabilization.Global.HeckeOrdinarySum
import Langlands.Stabilization.Global.HeckePairSum
import Langlands.Stabilization.Global.HeckeWeight
import Langlands.Stabilization.Global.HeckeCorollary

/-! # Twisted stabilization on the global Hecke space -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup

universe r u v w b k

namespace HeckeCentre

/-- Inputs to the coefficient calculation in the universes of the
adelic endoscopic family. -/
structure Laws : Prop where
  weights : HeckeWeightStatement.{0}
  comparison : Coefficient.MWArthurCoefficientStatement.{0}
  determinant : Coefficient.ArthurDeterminantStatement.{0}
  kernel : Endoscopy.Data.OutKernelStatement.{0}
  indices : Coefficient.AutomorphismIndicesStatement.{0}
  even : EvenFixedCentreStatement.{0}
  orders : KappaOrdersStatement.{0}
  cyclic : Coefficient.KerOneStatement
  products : HeckeKernelsStatement.{0}

end HeckeCentre

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {A : Type b} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type k} (H : HeckeLevi X A κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {SpecIndex : Type w}

/-- The joint labels at a level use the same adelic twist, spectrum and
norms as the global family. The level may depend on the test. -/
inductive HeckeLevi.AtTest (I : ℝ → X.D.space →ₗ[ℂ] ℂ)
    (V : Finset (FinitePlace F)) (f : X.Level V) (d : SpecIndex → ℂ) :
    ∀ {T : AdelicTwist F X.G}, AdelicSpectrum.{v,w} T K ram SpecIndex →
      AdelicSpectralNorms T → T.Test → Prop where
  | joint (J : HeckeJoint X V) (S : AdelicSpectrum.{v,w} J.twist K ram SpecIndex)
      (φ : J.twist.Test) (pairs : H.PairTrace J S d f φ)
      (trace : ∀ t, 0 ≤ t → H.AtRadius J t (I t)) :
      HeckeLevi.AtTest I V f d S J.norms φ

namespace HeckeDiagram

variable {Index : Type u} {D₀ : Diagram.{r,u} F Index}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram SpecIndex}

/-- Index the Hecke system by the actual full family of elliptic data.
The ambient order and the two finite factors determine every weight. -/
structure Twisted (D : HeckeDiagram D₀) (B : AdelicEndoscopicFamily.{v,w,v,w,0} S) where
  full : B.Exhausts false
  modelOrder : ℕ
  model : HeckeCentre.Model B.L modelOrder
  reductive : B.L.toMatrixLGroup.IsReductiveModel
  cartan : ∀ j, Coefficient.HasDiagonalCartan (B.datum j).datum.dual
  ambient : ∀ j, HeckeCentre.CyclicPieces (B.globalData j).G.ρ
  source : ∀ j, HeckeCentre.CyclicPieces (B.globalData j).H.ρ
  site : B.J → Index
  quasi : ∀ j, (D₀.site (site j)).S.G.toMultipleGroup.IsQuasiSplit
  M : ∀ j, HeckeMatching X (D.X (site j))

namespace Twisted

variable {D : HeckeDiagram D₀} {B : AdelicEndoscopicFamily.{v,w,v,w,0} S}
  (P : D.Twisted B)

def system : HeckeSystem X B.J where
  Y j := D.X (P.site j)
  M := P.M
  iota j := (HeckeCentre.weight (B.datum j).datum P.modelOrder : ℂ)
  active := B.E

def forms (t : ℝ) : P.system.Forms := fun j => D.residual (P.site j) t

/-- Match on one sufficiently large level, using the recursive ordinary
comparison at every contributing datum. -/
def Covers (N : AdelicSpectralNorms T) (d : SpecIndex → ℂ)
    (I : ℝ → X.D.space →ₗ[ℂ] ℂ) : Prop :=
  ∀ f : X.D.space, ∃ V, X.V ⊆ V ∧ ∃ a : X.Level V, includeLevel a = f ∧
    ∃ φ : T.Test, H.AtTest I V a d S N φ ∧
    ∃ g : Tests B, Matching B V φ g ∧
    ∃ h : P.system.Tests, P.system.Matching V a h ∧
      ∀ j ∈ B.E V, Aligned.{r,u,v,w,0} D (P.site j) (h j) (sourceTest B j (g j))

structure Identity (t : ℝ) (L : X.D.space →ₗ[ℂ] ℂ) : Prop where
  central : X.D.X = ⊥
  character : X.D.χ = 1
  existence : ∀ f : X.D.space, ∃ h : P.system.Tests, ∀ j, (P.M j).Matches f (h j)
  sum : ∀ (f : X.D.space) (h : P.system.Tests), (∀ j, (P.M j).Matches f (h j)) →
    HasSum (fun j => P.system.iota j * P.forms t j (h j)) (L f)
  support : ∀ V, X.V ⊆ V → ∀ a : X.Level V, ∀ j ∉ B.E V,
    ∀ g, (P.M j).Matches (includeLevel a) g → P.forms t j g = 0
  finite : P.system.Total L (P.forms t)

end Twisted
end HeckeDiagram

/-- Arthur (3.2.3) in the three twisted models, with MW X.8.1 (2)
as the comparison at individual pairs. -/
def HeckeTwistedStatement : Prop :=
  HeckeCentre.Laws → Laws.{v,w,0} → FixedRadiusStatement.{b,0,k} →
  HeckePairSumStatement.{b,k,v,w} → HeckeComponentStatement.{r} →
  HeckeProperStatement.{r,u} → HeckeDictionaryStatement.{r,v,w} →
  HeckeOrdinarySumStatement.{r,u,v,w,0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type b} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type k} (H : HeckeLevi X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram SpecIndex}
    {Index : Type u} {D₀ : Diagram.{r,u} F Index} {D : HeckeDiagram D₀}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (P : D.Twisted B)
    (N : AdelicSpectralNorms T) (d : SpecIndex → ℂ)
    (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D),
    D.Inputs → P.system.Admissible → (∀ t, 0 ≤ t → ExpandsAt X.V (I t) (R t)) →
    S.IsSemiFinite N d → B.Inputs N → PreservesSize B N →
    (∀ V, X.V ⊆ V → ram ⊆ V → AtPairs B d V) →
    P.Covers H N d I →
    (∀ j, P.system.iota j = B.weight j) ∧
    (∀ t, 0 ≤ t → P.Identity t (I t)) ∧ P.system.Stabilizes I R P.forms

end Langlands.Stabilization.Global
