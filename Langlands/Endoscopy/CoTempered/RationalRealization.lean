import Langlands.Endoscopy.Classification.LocalRationalAubert
import Langlands.Endoscopy.CoTempered.AlmostSupercuspidal
import Langlands.Representation.Exponents.ArbitraryParabolicInduction
import Langlands.Representation.Exponents.ContractingCocharacterUnitaryExponent
import Langlands.Representation.Aubert.General.OperatorTransport

/-! # Connected realizations of classical parabolic systems -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Langlands.Endoscopy.Classification Aubert.General Aubert.General.RationalPointFamily
open Aubert.General.RepresentedParabolic

universe u v

/-- A chart on a concrete group of points, with the rational topology on the source. -/
structure RationalRealization (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : Type u) [Group G] [TopologicalSpace G] where
  chart : LocalGroup.RationalChart F
  equiv : chart.X ≃ₜ* G

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

namespace RationalRealization
variable (D : RationalRealization F G)

/-- View a smooth action on the concrete group as a rational-point action. -/
abbrev rep (π : SmoothRep.{0,u,v} ℂ G) := SmoothRep.pullback D.equiv π

/-- Transport on the exact finite-length Grothendieck group. -/
abbrev classMap := SmoothRep.FiniteLengthGrothendieckGroup.pullback.{u,u,v} D.equiv

/-- The unadjusted rational operator in the simple-root cardinality convention. -/
abbrev op := canonicalRationalAlternatingOperator.{u,v} D.chart.reductive D.chart.i
  D.chart.ν D.chart.maximal D.chart.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength

/-- Actual cuspidal series on rational points for the chosen standard Levi. -/
abbrev InSeries (I : Finset D.chart.Roots) (π : SmoothRep.{0,u,max (u+1) v} ℂ G) : Prop :=
  IsInCuspidalSeries.{u,u,max (u+1) v} (parabolic D.chart.i D.chart.ν)
    (levi D.chart.i D.chart.ν) (unipotent D.chart.i D.chart.ν)
    (isSemidirectDecomposition_of_standardCocharacterStatement D.chart.i D.chart.ν
      standardCocharacter D.chart.reductive D.chart.maximal D.chart.generic)
    (canonicalStandardUnipotent_isClosed D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic) I (canonicalStandardLevi_isClosed D.chart.i D.chart.ν I)
    (isSemidirectDecomposition_in_levi D.chart.i D.chart.ν standardLeviIntersection
      D.chart.reductive D.chart.maximal D.chart.generic I) (D.rep π)

/-- The signed class identity for finite-length actions. The sign refers to the
support of the first argument. -/
def IsAubertDual (π σ : SmoothRep.{0,u,max (u+1) v} ℂ G) : Prop :=
  ∃ (I : Finset D.chart.Roots) (_ : D.InSeries I π) (hπ : π.HasFiniteLength)
    (hσ : σ.HasFiniteLength),
    D.op (D.classMap (SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation π hπ)) =
      (-1 : ℤ) ^ I.card • D.classMap (SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation σ hσ)

/-- Change of chart carrying `y` to the point corresponding to `x y x⁻¹`. -/
def conjugated (x : D.chart.X) : D.chart.X ≃ₜ* G :=
  ContinuousMulEquiv.trans
    { toMulEquiv := MulAut.conj x
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const } D.equiv

end RationalRealization

variable {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E] {P : Subgroup G}

/-- Realize a specified parabolic, Levi and radical by literal point images.
The scalar cocharacter contracts exactly the indicated radical. -/
structure ClassicalLevi.RationalData (L : ClassicalLevi E P) (D : RationalRealization F G) where
  Q : GroupScheme (Spec (CommRingCat.of F))
  M : GroupScheme (Spec (CommRingCat.of F))
  U : GroupScheme (Spec (CommRingCat.of F))
  A : CommGroupScheme (Spec (CommRingCat.of F))
  p : Q ⟶ D.chart.G
  l : M ⟶ Q
  r : U ⟶ Q
  a : A.toGrp ⟶ M
  hp : IsParabolicSubgroup p
  hl : IsRationalLeviSubgroup l
  hr : LeviSubgroup.IsGeometricUnipotentRadical r
  hmul : IsIso (subgroupMultiplication l r)
  ha : IsSplitComponent a
  pointP : ∀ y, y ∈ pointImage p ↔ D.equiv y ∈ P
  pointM : ∀ y, y ∈ pointImage (l ≫ p) ↔ D.equiv y ∈ L.M
  pointU : ∀ y, y ∈ pointImage (r ≫ p) ↔ D.equiv y ∈ L.U
  c : cocharacterLattice A
  scalar : ∀ t : Fˣ, L.equiv (GroupTransport.subgroupEquiv D.equiv pointM
    (splitComponentPointsMap (l ≫ p) a (CocharacterUniformizer.cocharacterPoints F A c t))) =
      (GeneralLinear.scalar (Units.map (algebraMap F E : F →* E) t), 1)
  orientation : SubgroupFunctor.range (r ≫ p) =
    Dynamic.unipotent (CommGroupScheme.groupHom c ≫ a ≫ l ≫ p)
  J : Finset D.chart.Roots
  maximal : IsCoatom J
  x : D.chart.X
  standardP : ∀ y, y ∈ parabolic D.chart.i D.chart.ν J ↔ D.conjugated x y ∈ P
  standardM : ∀ y, y ∈ levi D.chart.i D.chart.ν J ↔ D.conjugated x y ∈ L.M
  standardU : ∀ y, y ∈ unipotent D.chart.i D.chart.ν J ↔ D.conjugated x y ∈ L.U

/-- Connected realization and coordinates for every specified maximal proper parabolic. -/
structure ClassicalParabolics.RationalRealization (C : ClassicalParabolics E G)
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra F E] extends CoTempered.RationalRealization F G where
  data : ∀ P (h : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P),
    (C.levi P h).RationalData toRationalRealization

namespace ClassicalLevi.RationalData
variable {L : ClassicalLevi E P} {D : RationalRealization F G} (R : L.RationalData D)

/-- The literal Levi image with the concrete Levi coordinates. -/
abbrev pointEquiv := GroupTransport.subgroupEquiv D.equiv R.pointM

/-- The standard Levi with the coordinates transported through the chosen conjugation. -/
abbrev standardEquiv := GroupTransport.subgroupEquiv (D.conjugated R.x) R.standardM

end ClassicalLevi.RationalData
end Langlands.Endoscopy.CoTempered
