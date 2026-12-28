import Langlands.Endoscopy.Tempered.OrdinaryFactorNeighborhoodStatement
import Langlands.Endoscopy.Tempered.SourceNeighborhoodStatement

/-! # Normalizing the ordinary source rows by the group transfer factor -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace BaseChange KernelRows ChartRows TraceFormula Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe i j

/-- The source representatives cover precisely the matching group orbits
at `h`. Their weights include the discriminant on the endoscopic side. -/
def ChartRows.GroupRow {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (Δ : rationalPoints H → rationalPoints G → ℂ)
    {I : Type i} (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
    (h : rationalPoints H) (c : I) : Prop :=
  (∀ g, Matching C h g ↔ ∃ b, ∃ v : rationalPoints G, v⁻¹ * T.rep c b * v = g) ∧
  ∀ b, T.factor c (T.rep c b) =
    Δ h (T.rep c b) * twistedDiscriminantFactor F (conjugation H h).toLinearEquiv

/-- Absorb the common neighborhood constant into the Lie data, retaining
the kernel comparison and obtaining the actual source weights in every
exponential chart, including the condition for a nonempty source fiber. -/
def OrdinarySourceChartStatement : Prop :=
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
    ∀ Δ, B.Absolute Δ → ∃ (E : OrdinaryData G H) (a : ℂ), a ≠ 0 ∧
      E.rows = D.rows ∧ E.image = D.image ∧ (∀ y x, E.Δ y x = a * D.Δ y x) ∧
      OrdinaryGeometry C E ∧ OrdinaryComparison K E P Q ∧ KernelRows.Homogeneous E ∧
      ∀ᶠ y in 𝓝 (0 : Space H), y ∈ E.rows → ∀ h, IsLieExponential H y h →
        ∀ (e : OpenPartialHomeomorph (Space G) (rationalPoints G)),
        (∀ x ∈ e.source, IsLieExponential G x (e x)) →
        ∀ {I : Type i} (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
          (c : I), GroupRow C Δ T h c →
          SourceAt E e T y c ∧ (Nonempty (T.Rep c) → ∃ x, E.image y x)

end Langlands.Endoscopy.Tempered
