import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Geometry.Building.BruhatTitsCompletionCertificateStatement
import Langlands.Geometry.Building.KPMoyPrasadLieLattices
import Langlands.Geometry.Building.KPLieFiltrationOnBuilding
import Langlands.Geometry.Building.KPCentralizerModelProof
import Langlands.Geometry.Building.KPAffineRootGroupModelProof
import Langlands.Geometry.Building.TorusFiltration.OrderProof

/-! # Normalized charts and the Kaletha–Prasad building of one local field

For a valid Bruhat–Tits assignment `𝔅` with unramified descent, a normalized
chart `C` realizing a transport, and a position `v` of that transport, this
module states that the chart determines a point of the reduced building of
`C.G` in the datum `𝔅.datum F C.G C.redG`:

* `Chart.KPLatticeAt`: the rational split-bound lattices of `C` at `v` are the
  real-depth Moy–Prasad lattices `𝔤_{y,d}` at `y = g • x`, for all rational `d`;
* `Chart.KPFixerAt`: the full fixer `C.Fixes v` is the bounded point stabilizer
  `G(F)^1 ∩ Stab(y)` (`compactStabilizer`);
* `FacetKPPointStatement`: both hold for one point.

It also states the four inputs from which the main statement is assembled:
the lattice identification (`FacetKPLatticeStatement`), the compatibility of
the Moy–Prasad lattices with the building quotient
(`KPAdjointCompatibleStatement`), the determination of a building point by its
lattices (`KPLatticePointStatement`), and the reduction of the full fixer to
rational lattices (`FixesRationalStatement`). -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building
open scoped CategoryTheory.MonObj RationalLie ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- The Moy–Prasad Lie lattices `𝔤_{x,r} = Lie(𝒢_{x,r})` (KP 13.3.3) of a
Bruhat–Tits datum whose apartment axioms hold, built from the proved
centralizer models, affine root group models and minimal congruent order. -/
abbrev kpLieFiltration {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (Bd : KPBuildingDatum G) (hP : Bd.base.SatisfiesApartmentAxioms) :
    Bd.base.LieFiltrationData :=
  Bd.base.lieFiltrationData Langlands.Geometry.Building.centralizerModel
    affineRootGroupModel minimalCongruentOrder hP

namespace Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- At the point `g • x` of the reduced building, with `x` in the apartment of
the datum, the rational split-bound lattice of `C` at `v` and depth `d` is the
Moy–Prasad lattice `𝔤_{g • x, d} = Ad(g) 𝔤_{x,d}`, for every rational `d`. -/
def KPLatticeAt (C : Chart R P) (Bd : KPBuildingDatum C.G)
    (hP : Bd.base.SatisfiesApartmentAxioms) (v : ToralPoint D ℚ) (x : Bd.base.Apartment)
    (g : rationalPoints C.G) : Prop :=
  ∀ (d : ℚ) (X : RationalLie.Space C.G),
    C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G X).val ↔
      GenericLie.adjoint 𝒪[F] g⁻¹ ((GenericLie.equiv 𝒪[F] C.G).symm X) ∈
        (kpLieFiltration Bd hP).lieFiltrationReal x (d : ℝ)

/-- The full fixer of `C` at `v` is the bounded stabilizer `G(F)^1 ∩ Stab(g • x)`
of the point `g • x` of the reduced building, keeping all components. -/
def KPFixerAt (C : Chart R P) (Bd : KPBuildingDatum C.G) (v : ToralPoint D ℚ)
    (x : Bd.base.Apartment) (g : rationalPoints C.G) : Prop :=
  ∀ h : rationalPoints C.G,
    C.Fixes v h ↔ h ∈ Bd.base.compactStabilizer (g • Bd.base.apartmentMap x)

/-- A point `g • x` of the reduced building of the datum whose Moy–Prasad
lattices are the chart lattices at `v` and whose bounded stabilizer is the full
fixer at `v`. -/
structure KPPoint (C : Chart R P) (Bd : KPBuildingDatum C.G)
    (hP : Bd.base.SatisfiesApartmentAxioms) (v : ToralPoint D ℚ) where
  /-- The apartment point. -/
  x : Bd.base.Apartment
  /-- The translating rational point. -/
  g : rationalPoints C.G
  /-- The chart lattices are the Moy–Prasad lattices at `g • x`. -/
  lattice : C.KPLatticeAt Bd hP v x g
  /-- The full fixer is the bounded stabilizer of `g • x`. -/
  fixer : C.KPFixerAt Bd v x g

end Chart

/-- **One-field comparison.** For a valid Bruhat–Tits assignment with
unramified descent and a normalized chart realizing a transport at one of its
positions, the reduced building of the chart's group contains a point whose
Moy–Prasad lattices are the chart lattices at all rational depths and whose
bounded stabilizer is the full fixer. -/
def FacetKPPointStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ}
    (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    (∀ (F' : Type u) [Field F'] [ValuativeRel F'] [TopologicalSpace F']
      [IsNonarchimedeanLocalField F'] (G' : GroupScheme (Spec (CommRingCat.of F')))
      [IsAffineHom G'.X.hom] (hG' : IsConnectedReductive G'),
      (𝔅.datum F' G' hG').SatisfiesUnramifiedDescent) →
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    ∀ hP : (𝔅.datum F C.G C.redG).base.SatisfiesApartmentAxioms,
      Nonempty (C.KPPoint (𝔅.datum F C.G C.redG) hP v)

/-- **Lattice identification.** Under the hypotheses of
`FacetKPPointStatement`, the rational split-bound lattices of the chart at `v`
are the Moy–Prasad lattices at one point `g • x` of the reduced building, for
all rational depths. -/
def FacetKPLatticeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ}
    (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    (∀ (F' : Type u) [Field F'] [ValuativeRel F'] [TopologicalSpace F']
      [IsNonarchimedeanLocalField F'] (G' : GroupScheme (Spec (CommRingCat.of F')))
      [IsAffineHom G'.X.hom] (hG' : IsConnectedReductive G'),
      (𝔅.datum F' G' hG').SatisfiesUnramifiedDescent) →
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    ∀ hP : (𝔅.datum F C.G C.redG).base.SatisfiesApartmentAxioms,
      ∃ (x : (𝔅.datum F C.G C.redG).base.Apartment) (g : rationalPoints C.G),
        C.KPLatticeAt (𝔅.datum F C.G C.redG) hP v x g

/-- **KP 13.2–13.3 on the building.** For every datum of a valid assignment
with unramified descent, the Moy–Prasad lattices are transported by the
normalizer and stabilized by the subgroups `G(F)^♯_x`, so they descend to the
reduced building. -/
def KPAdjointCompatibleStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    (∀ (F' : Type u) [Field F'] [ValuativeRel F'] [TopologicalSpace F']
      [IsNonarchimedeanLocalField F'] (G' : GroupScheme (Spec (CommRingCat.of F')))
      [IsAffineHom G'.X.hom] (hG' : IsConnectedReductive G'),
      (𝔅.datum F' G' hG').SatisfiesUnramifiedDescent) →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
      (hP : (𝔅.datum F G hG).base.SatisfiesApartmentAxioms),
      (kpLieFiltration (𝔅.datum F G hG) hP).IsAdjointCompatible

/-- **Lattices determine the point.** For every datum of a valid assignment
with unramified descent, two points of the reduced building with the same
Moy–Prasad lattices at all rational depths are equal. -/
def KPLatticePointStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    (∀ (F' : Type u) [Field F'] [ValuativeRel F'] [TopologicalSpace F']
      [IsNonarchimedeanLocalField F'] (G' : GroupScheme (Spec (CommRingCat.of F')))
      [IsAffineHom G'.X.hom] (hG' : IsConnectedReductive G'),
      (𝔅.datum F' G' hG').SatisfiesUnramifiedDescent) →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
      (hP : (𝔅.datum F G hG).base.SatisfiesApartmentAxioms)
      (hL : (kpLieFiltration (𝔅.datum F G hG) hP).IsAdjointCompatible)
      (y y' : (𝔅.datum F G hG).base.ReducedBuilding),
      (∀ d : ℚ, (kpLieFiltration (𝔅.datum F G hG) hP).lieFiltrationOnBuilding hL y d =
        (kpLieFiltration (𝔅.datum F G hG) hP).lieFiltrationOnBuilding hL y' d) →
      y = y'

/-- **Rational lattices detect the full fixer.** At a position of a normalized
chart realizing a transport, a rational point lies in the full fixer exactly
when it has valuation height zero and preserves every rational split-bound
lattice. -/
def FixesRationalStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    ∀ h : rationalPoints C.G, C.Fixes v h ↔ valuationHeight C.G h = 0 ∧
      ∀ (d : ℚ) (X : RationalLie.Space C.G),
        C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G (h • X)).val ↔
          C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G X).val

end Langlands.Endoscopy.Weighted.Facet
