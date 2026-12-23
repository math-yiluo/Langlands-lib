import Langlands.Endoscopy.LieTrace.OrdinaryImplication
import Langlands.Endoscopy.LieTrace.NonstandardImplication
import Langlands.Endoscopy.LieTrace.ColumnTransfer
import Langlands.Endoscopy.LieKernel.Weil

/-! The ordinary and nonstandard rows of the local kernel comparisons. -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel Nonstandard
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- Fourier columns span the image of normalized orbital integrals on bounded families. -/
def BoundedImageStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ),
    P.IsKernel → HasColumnSpan P

section
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- One row for each pair of rational transversals at an ambient-regular element. -/
structure OrdinaryRow (K : Type u) [Field K] [Algebra F K] (D : OrdinaryData G H) where
  y : Space H
  mem : y ∈ D.rows
  X : Orbits G {x | D.image y x}
  Y : Orbits H (stable H K y)

def ordinarySource (K : Type u) [Field K] [Algebra F K] (D : OrdinaryData G H) :
    OrbitalRows G (OrdinaryRow K D) :=
  ⟨fun r => r.X.n, fun r => r.X.point, fun r j => D.Δ r.y (r.X.point j)⟩

def ordinaryTarget (K : Type u) [Field K] [Algebra F K] (D : OrdinaryData G H) :
    OrbitalRows H (OrdinaryRow K D) :=
  ⟨fun r => r.Y.n, fun r => r.Y.point, fun _ _ => 1⟩
end

/-- The finite ordinary fibres and bounded support comparison for the diagram relation. -/
def OrdinaryBoundsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H), IsConnectedReductive G →
    IsConnectedReductive S → IsConnectedReductive H → OrdinaryGeometry C D →
      OrdinaryFinite K D ∧ (ordinarySource K D).AdmitsCutoffs (ordinaryTarget K D)

section
variable {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K]
  {A B : DiagramPinned F K}

/-- A regular toral parameter and independent transversals of both rational loci. -/
structure ToralRow (T : LeviTriple A B) where
  X : ToralPoint A.datum K
  regular : ToralRegular X
  first : (stableToralClass A.pin X).Nonempty
  second : (stableToralClass B.pin (T.lieMap X)).Nonempty
  D : Orbits A.group (stableToralClass A.pin X)
  E : Orbits B.group (stableToralClass B.pin (T.lieMap X))

def firstRows (T : LeviTriple A B) : OrbitalRows A.group (ToralRow T) :=
  ⟨fun r => r.D.n, fun r => r.D.point, fun _ _ => 1⟩

def secondRows (T : LeviTriple A B) : OrbitalRows B.group (ToralRow T) :=
  ⟨fun r => r.E.n, fun r => r.E.point, fun _ _ => 1⟩
end

/-- Regular elements have regular geometric toral parameters. -/
def ToralCoverageStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] (A : DiagramPinned F K), IsConnectedReductive A.group →
    ∀ z, Regular A.group z → ∃ X, ToralRegular X ∧ z ∈ stableToralClass A.pin X

/-- Bounded support comparison for both orientations of a single Levi triple. -/
def NonstandardBoundsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : LeviTriple A B),
    (firstRows T).AdmitsCutoffs (secondRows T) ∧ (secondRows T).AdmitsCutoffs (firstRows T)

/-- Pass from the analytic image and geometric bounds to both local implications. -/
def ComparisonReductionStatement : Prop :=
  (ColumnTransferStatement.{u,u} → WeilStatement.{u} → BoundedImageStatement.{u} →
    OrdinaryBoundsStatement.{u} → OrdinaryImplicationStatement.{u}) ∧
  (ColumnTransferStatement.{0,0} → WeilStatement.{0} → BoundedImageStatement.{0} →
    ToralCoverageStatement → NonstandardBoundsStatement → NonstandardImplicationStatement)

end Langlands.Endoscopy.LieTrace
