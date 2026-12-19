import Langlands.Endoscopy.Weighted.CentralProjection.StableClasses
import Langlands.Endoscopy.Weighted.CentralProjection.IwasawaVertices
import Langlands.Endoscopy.Weighted.CentralProjection.LieFactors
import Langlands.Endoscopy.Weighted.CentralProjection.ClassSum

/-! # Central comparison of the trivial-datum weighted Lie class sums -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open _root_.AlgebraicGeometry CategoryTheory MeasureTheory MulAction QuotientIntegration
open ActionOrbital
open scoped CategoryTheory.MonObj

universe u v w a b g h l x r l' x' r' t

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (Γ : Type v) [Group Γ] (P : Type w) [Finite P]

/-- Data for a rational Levi class sum, with ambient group action on `A`.
The index type `P` labels the parabolics with the chosen Levi. -/
structure LieSide (A : Type a) where
  G : Type g
  [groupG : Group G]
  [topG : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  [haus : T2Space G]
  [lc : LocallyCompactSpace G]
  [sc : SecondCountableTopology G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  [action : MulAction G A]
  M : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine M.X.left]
  family : IwasawaFamily G M P
  model : StableModel.{v,g,a,l,x} Γ family.incl.range A
  [finite : Finite model.Classes]
  [quotientSpace : ∀ c, MeasurableSpace (LeftQuotient (stabilizer G (model.point c)))]
  [quotientBorel : ∀ c, BorelSpace (LeftQuotient (stabilizer G (model.point c)))]
  ν : ∀ c, Measure (LeftQuotient (stabilizer G (model.point c)))
  V : Type r
  [norm : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [dim : FiniteDimensional ℝ V]
  [measV : MeasurableSpace V]
  [borelV : BorelSpace V]
  dm : Measure V
  [haar : dm.IsAddHaarMeasure]
  π : (GroupScheme.rationalCharacters M →+ ℝ) →ₗ[ℝ] V

attribute [instance] LieSide.groupG LieSide.topG LieSide.tg LieSide.haus LieSide.lc LieSide.sc
  LieSide.meas LieSide.borel LieSide.action LieSide.affine LieSide.finite LieSide.quotientSpace
  LieSide.quotientBorel LieSide.norm LieSide.space LieSide.dim LieSide.measV LieSide.borelV LieSide.haar

namespace LieSide

variable {F Γ P} {A : Type a} {B : Type b}
  [LieRing A] [LieAlgebra F A] [LieRing B] [LieAlgebra F B]
  (C : LieSide F Γ P A) (E : LieSide F Γ P B)

def vertices (p₀ : P) (c : C.model.Classes) :=
  C.family.vertices C.π p₀ (stabilizer C.G (C.model.point c))

/-- The unit test and coefficient one on every rational class. -/
def value [FiniteDimensional F A] (p₀ : P) (U : Set A) : ℂ :=
  lieClassSum F C.G C.model.point (unitTest U) C.ν C.dm (C.vertices p₀) (fun _ => 1)

/-- Comparison data before choosing unit tests or matching the quotient measures. -/
structure Comparison (j : E.G →* C.G) (z : A) (d : B →ₗ⁅F⁆ A) where
  continuous : Continuous j
  generates : GeneratesModuloCover j C.family.incl.range
  preimage : C.family.incl.range.comap j = E.family.incl.range
  regular : C.model.Regular.{t}
  projection : C.model.Projection E.model (fun b => z + d b)
  central : ∀ a : A, ⁅z, a⁆ = 0
  spans : SpansModuloCenter d
  adjoint : ∀ g : C.G, ∃ e : A ≃ₗ⁅F⁆ A, ∀ x, e x = g • x
  fixed : ∀ h, j h • z = z
  action : ∀ h b, d (h • b) = j h • d b
  levi : E.M ⟶ C.M
  compatible : C.family.Compatible E.family j levi
  realMap : E.V ≃ₗ[ℝ] C.V
  height : ∀ y : GroupScheme.rationalCharacters E.M →+ ℝ,
    C.π (y.comp (GroupScheme.characterRestrict levi)) = realMap (E.π y)
  measure : C.dm = E.dm.map realMap

/-- Haar comparison only at actual pairs of matching representatives and
their conjugators, with stabilizer identification available. -/
def MatchingMeasures (j : E.G →* C.G) (f : B → A) : Prop :=
  ∀ (c : C.model.Classes) (r : E.model.Classes) (a : C.family.incl.range),
    a.val⁻¹ • C.model.point c = f (E.model.point r) →
    IsStabilizer j (stabilizer C.G (C.model.point c)) (stabilizer E.G (E.model.point r)) a.val →
    Nonempty (MatchedHaar j (stabilizer C.G (C.model.point c))
      (stabilizer E.G (E.model.point r)) a.val (C.ν c) (E.ν r))

end LieSide

/-- Conditional comparison for one node. Only the original unit set needs
compact openness and only the ambient orbits need closedness. -/
def LieComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type v} [Group Γ] {P : Type w} [Finite P]
    {A : Type a} {B : Type b} [LieRing A] [LieAlgebra F A] [LieRing B] [LieAlgebra F B]
    [FiniteDimensional F A] [FiniteDimensional F B]
    [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A]
    (C : LieSide.{u,v,w,a,g,l,x,r} F Γ P A) (E : LieSide.{u,v,w,b,h,l',x',r'} F Γ P B)
    [ContinuousSMul C.G A] (j : E.G →* C.G) [j.range.Normal] (z : A) (d : B →ₗ⁅F⁆ A),
    C.Comparison.{u,v,w,a,b,t} E j z d →
    (∀ c, IsClosed (orbit C.G (C.model.point c))) →
    C.MatchingMeasures E j (fun b => z + d b) →
    ∀ (p₀ : P) (U : Set A) (U' : Set B), IsOpen U → IsCompact U →
      (∀ b, z + d b ∈ U ↔ b ∈ U') → C.value p₀ U = E.value p₀ U'

end Langlands.Endoscopy.Weighted.CentralProjection
