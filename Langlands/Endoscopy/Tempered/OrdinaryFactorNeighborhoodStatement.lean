import Langlands.Endoscopy.Tempered.ExponentialRelativeFactorStatement
import Langlands.Endoscopy.Tempered.ImageDescentStatement

/-! # One normalization on an ordinary exponential neighborhood -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie HarmonicAnalysis LieTrace LieTrace.OrdinaryContext
open LieKernel TransferFactor Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

namespace ChartRows

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field K] [Algebra F K] [IsSepClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

/-- Existence on prescribed diagrams and independence of diagrams and choices
for this particular ordinary context. -/
def RelativeWellDefined (C : OrdinaryContext K G S H) : Prop :=
  ∀ {y x y' x'} (d : C.Diagram y x) (d' : C.Diagram y' x'),
    (∃ v, RelativeValue d d' v) ∧
    ∀ (e : C.Diagram y x) (e' : C.Diagram y' x') (v w : ℂ),
      RelativeValue d d' v → RelativeValue e e' w → v = w

/-- The domain of strongly regular matching group pairs. -/
def Matching (C : OrdinaryContext K G S H) (h : rationalPoints H) (g : rationalPoints G) : Prop :=
  IsStronglyRegularPoint F K (rationalCoeffEquiv F G g) ∧
  IsStronglyRegularPoint F K (rationalCoeffEquiv F H h) ∧
  IsImage C.pinS C.pinH C.ell.toAddMonoidHom C.twist
    (rationalCoeffEquiv F H h) (rationalCoeffEquiv F G g)

variable {C : OrdinaryContext K G S H} {W : Type} [Group W] [TopologicalSpace W]
    (B : GroupFactors C W)

/-- One admissible choice of continuous toral auxiliary data per diagram,
at some point of the torus. -/
def GroupFactors.AuxiliaryOn [TopologicalSpace K] {y x} (d : C.Diagram y x) : Prop :=
  ∃ h p a χ χW sT R b RH bH j r rH,
    let A : QuasiSplitChoice F K B.L.untwisted S H :=
      ⟨_, d.target.Z.i, d.target.Z.maximal, _, d.target.Y.i, d.target.a.hom, p,
        a, χ, χW, sT, R, b, RH, bH, j, r, rH⟩
    B.Valid h A ∧ ToralAuxiliary B.D B.q B.pair B.s₀ B.sH A

/-- The properties of an absolute group factor needed on the matching locus. -/
def GroupFactors.Absolute (Δ : rationalPoints H → rationalPoints G → ℂ) : Prop :=
  (∀ h g, Matching C h g → Δ h g ≠ 0) ∧
  (∀ h g, Matching C h g → ∀ (a : rationalPoints H) (b : rationalPoints G),
    Δ (a * h * a⁻¹) (b * g * b⁻¹) = Δ h g) ∧
  ∀ h g h' g' r, Matching C h g → Matching C h' g' → B.Relative h g h' g' r →
    Δ h g = Δ h' g' * r

end ChartRows

open ChartRows

/-- One nonzero scalar compares the group factor with the ordinary Lie
factor on every matching exponential pair above a neighborhood in `Lie H`. -/
def OrdinaryFactorNeighborhoodStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K] [Algebra F K]
    [IsAlgClosure F K], Continuous (algebraMap F K) →
    ∀ {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {W : Type} [Group W] [TopologicalSpace W]
    (B : GroupFactors C W), IsConnectedReductive G → IsConnectedReductive S →
    IsConnectedReductive H → RelativeWellDefined C →
    (∀ {y x} (d : C.Diagram y x), B.AuxiliaryOn d) →
    ∀ (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
    OrdinaryGeometry C D → P.IsKernel → OrdinaryComparison K D P Q →
    ∀ Δ, B.Absolute Δ → ∃ c : ℂ, c ≠ 0 ∧
      ∀ᶠ y in 𝓝 (0 : Space H), y ∈ D.rows → ∀ x, D.image y x →
        ∀ h g, IsLieExponential H y h → IsLieExponential G x g →
          Δ h g * (lieDiscriminantFactor F y : ℂ) =
            (c * D.Δ y x) * (lieDiscriminantFactor F x : ℂ)

end Langlands.Endoscopy.Tempered
