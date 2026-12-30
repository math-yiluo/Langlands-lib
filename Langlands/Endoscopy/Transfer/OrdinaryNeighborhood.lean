import Langlands.Endoscopy.Transfer.ExponentialComparison
import Langlands.Endoscopy.Tempered.OrdinarySourceChartStatement
import Langlands.Endoscopy.Tempered.QuasiSplitRowsStatement
import Langlands.Endoscopy.Tempered.OrdinaryCutoffStatement
import Langlands.Endoscopy.Tempered.SmallStableStatement
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Ordinary transfer at the identity from group and Lie data -/

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Weighted Weighted.RationalLie
open LieTrace Tempered.ChartRows LocalGalois
open scoped SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie Weighted.RationalLie

/-- Agreement of the ordinary group data with a pinned context, absolute factor and
Haar measures. The factor on the auxiliary extension is compared near the identity. -/
structure OrdinaryAlignment {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y) {S : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom S.X.hom] [LocallyOfFiniteType S.X.hom]
    (C : OrdinaryContext (AlgebraicClosure F) X.G S Y.H)
    {ψ : UnitaryAdditiveCharacter F} (P : LieKernel.Kernel X.G ψ) (Q : LieKernel.Kernel Y.H ψ)
    (Δ : rationalPoints Y.H → rationalPoints X.G → ℂ) : Prop where
  source : X.α = Iso.refl X.G
  target : Y.θ = Iso.refl Y.H
  auxiliary : Y.φ = Iso.refl Y.J
  trivial : X.D.ω = 1
  row : ∀ p : Descent.Rows A, QuasiSplitRow C (Y.E.project p.val.val)
  lift : ∀ h g, Tempered.ChartRows.Matching C h g → ∃ p : Descent.Rows A, Y.E.project p.val.val = h
  locus : ∀ (p : Descent.Rows A) g, g ∈ A.N.locus Y.E p.val ↔
    Tempered.ChartRows.Matching C (Y.E.project p.val.val) g
  factor : ∃ b : ℂˣ, ∀ᶠ z in 𝓝 (1 : rationalPoints Y.J), ∀ p : Descent.Rows A, p.val.val = z →
    ∀ i : ↥(A.reps p).reps, rawFactor A.A p.val i.val = (b : ℂ) * Δ (Y.E.project z) i.val.val
  dg : X.D.dg = P.dg.val
  dh : Y.S.dg = Q.dg.val
  srcHaar : ∀ (p : Regular X.α) x (hx : LieKernel.Regular X.G x), IsLieExponential X.G x p.val →
    HEq (X.D.full p).dh (P.measures x hx).dh
  tgtHaar : ∀ (q : Regular Y.φ) y (hy : LieKernel.Regular Y.H y),
    neutralPoints (Y.S.projection q).i = (rationalTwist Y.θ).centralizer (Y.E.project q.val) →
    IsLieExponential Y.H y (Y.E.project q.val) → HEq (Y.S.measures q).dh (Q.measures y hy).dh

/-- Use the topology of the spectral norm extending the local field norm. -/
def SpectralAuxiliary {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext (AlgebraicClosure F) G S H} {W : Type} [Group W] [TopologicalSpace W]
    (B : GroupFactors C W) : Prop :=
  letI := localNormedField F
  letI := localNormedField_ultrametric F
  letI := localNormedField_complete F
  letI := spectralNorm.normedField F (AlgebraicClosure F)
  ∀ {y x} (d : C.Diagram y x), B.AuxiliaryOn d

/-- A single exponential neighborhood with all relative factor comparisons, and
matching at the identity conditional on ordinary Lie transfer from comparison. -/
def OrdinaryNeighborhoodStatement : Prop :=
  Tempered.GeometricChartStatement.{0} → Tempered.SmallStableStatement.{0} →
  Tempered.StableDiscriminantStatement.{0} → Tempered.OrdinaryCutoffStatement →
  Tempered.QuasiSplitRowsStatement → Tempered.ImageDescentStatement →
  Tempered.OrdinarySourceChartStatement.{0,0} → OrdinaryBoundsStatement.{0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y) {S : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom S.X.hom] [LocallyOfFiniteType S.X.hom]
    (C : OrdinaryContext (AlgebraicClosure F) X.G S Y.H), IsConnectedReductive S →
    C.CarriesRoots → RelativeWellDefined C →
    ∀ {W : Type} [Group W] [TopologicalSpace W] (B : GroupFactors C W), SpectralAuxiliary B →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : LieKernel.Kernel X.G ψ) (R : LieKernel.Kernel S ψ)
      (Q : LieKernel.Kernel Y.H ψ) (D : LieKernel.OrdinaryData X.G Y.H),
    OrdinaryGeometry C D → C.Compatible P R Q → LieKernel.OrdinaryComparison (AlgebraicClosure F) D P Q →
    ∀ Δ, B.Absolute Δ → OrdinaryAlignment A C P Q Δ →
    (∃ E : LieKernel.OrdinaryData X.G Y.H, E.rows = D.rows ∧ E.image = D.image ∧
      (∃ a : ℂ, a ≠ 0 ∧ ∀ y x, E.Δ y x = a * D.Δ y x) ∧
      OrdinaryGeometry C E ∧ LieKernel.OrdinaryComparison (AlgebraicClosure F) E P Q ∧
      ∃ (L : Chart X.α) (M : Chart Y.θ) (U : Lift Y.S M) (N : Neighborhood A E P Q L M U),
        N.Relative) ∧
    (OrdinaryImplicationStatement.{0} → Descent.AtIdentity A)

end Langlands.Endoscopy.Transfer.Exponential
