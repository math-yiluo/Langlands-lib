import Langlands.Endoscopy.Tempered.OrdinarySourceChartStatement
import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Measured ordinary source fibers for the normalized Lie data -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace BaseChange KernelRows ChartRows TraceFormula Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe i j

/-- A single normalization of the Lie data works for all source charts.
Both directions of orbit coverage and the quotient normalizations are included. -/
def OrdinarySourceFiberStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K] [Algebra F K]
    [IsAlgClosure F K], Continuous (algebraMap F K) →
    ∀ {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {W : Type} [Group W] [TopologicalSpace W]
    (B : GroupFactors C W), IsConnectedReductive S → IsConnectedReductive H →
    C.CarriesRoots → RelativeWellDefined C →
    (∀ {y x} (d : C.Diagram y x), B.AuxiliaryOn d) →
    ∀ (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
    OrdinaryGeometry C D → ∀ hP : P.IsKernel, CompactNormalized P.measures →
    OrdinaryComparison K D P Q → ∀ Δ, B.Absolute Δ →
    ∃ E : OrdinaryData G H, E.rows = D.rows ∧ E.image = D.image ∧
      (∃ a : ℂ, a ≠ 0 ∧ ∀ y x, E.Δ y x = a * D.Δ y x) ∧
      OrdinaryGeometry C E ∧ OrdinaryComparison K E P Q ∧ KernelRows.Homogeneous E ∧
      OrdinaryFinite K E ∧ (ordinarySource K E).AdmitsCutoffs (ordinaryTarget K E) ∧
      ∃ hX : ∀ r b, Regular G ((ordinarySource K E).point r b),
      (∀ r b, Regular H ((ordinaryTarget K E).point r b)) ∧
      ∀ e : OpenPartialHomeomorph (Space G) (rationalPoints G), 0 ∈ e.source →
      (∀ x ∈ e.source, IsLieExponential G x (e x)) →
      ∀ᶠ y in 𝓝 (0 : Space H), ∀ r : OrdinaryRow K E, r.y = y →
        ∀ h, IsLieExponential H y h →
        ∀ {I : Type i} (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
          (c : I), GroupRow C Δ T h c →
          (∀ b b' (v : rationalPoints G), v⁻¹ * T.rep c b * v = T.rep c b' → b = b') →
          (∀ b, ∃ k : HasLargestCompactOpenSubgroup
            (twistedCentralizer (MonoidHom.id _) (T.rep c b)), T.centralizerMeasure (T.rep c b) = k.haar) →
          Fiber T e c (rows P hP.converges (ordinarySource K E) hX r)

end Langlands.Endoscopy.Tempered
