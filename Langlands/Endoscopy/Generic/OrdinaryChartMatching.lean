import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement

/-! # Local matching from ordinary group fibers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis LieKernel LieTrace BaseChange TraceFormula Filter
open Tempered Tempered.KernelRows Tempered.ChartRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology

universe i j k p

/-- Local fibers at the original scale suffice for the neighborhood criterion
at every nonzero scale on the two Lie algebras. -/
def OrdinaryChartMatchingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (K : Type) [Field K] [Algebra F K] (D : OrdinaryData G H)
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ)
    (hp : LieTrace.Converges P) (hq : LieTrace.Converges Q)
    (hX : ∀ r j, Regular G ((ordinarySource K D).point r j))
    (hY : ∀ r j, Regular H ((ordinaryTarget K D).point r j)) (d d' : ℕ),
    CoherentMeasures G P.dg P.measures → CoherentMeasures H Q.dg Q.measures →
    (∀ x, Regular G x → orbitDim G x = d) → (∀ y, Regular H y → orbitDim H y = d') →
    KernelRows.Homogeneous D →
    let X := rows P hp (ordinarySource K D) hX
    let Y := rows Q hq (ordinaryTarget K D) hY
    ∀ {I : Type i}
      (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
      (R : TwistedTransferDatum.{0,i,k} (rationalPoints H) (MonoidHom.id _) I)
      (e : OpenPartialHomeomorph (Space G) (rationalPoints G))
      (a : OpenPartialHomeomorph (Space H) (rationalPoints H)),
    T.IsNormalized P.dg.val → R.IsNormalized Q.dg.val → ConjugacyChart e → ConjugacyChart a →
    ∀ {C : Type p} [TopologicalSpace C] (c : I → C)
      (v : rationalPoints G → C) (w : rationalPoints H → C) (U : Set C),
    ContinuousAt v 1 → ContinuousAt w 1 → w 1 = v 1 → U ∈ 𝓝 (v 1) →
    (∀ idx j g, v (g⁻¹ * T.rep idx j * g) = c idx) →
    (∀ idx j h, w (h⁻¹ * R.rep idx j * h) = c idx) →
    (∀ idx, c idx ∈ U → ∃ r, Fiber T e idx (X r) ∧ Fiber R a idx (Y r)) →
    OrbitalNeighborhoods X Y F e a d d' (fun f h => ∀ idx, ordinarySum T idx f = ordinarySum R idx h)

end Langlands.Endoscopy.Generic
