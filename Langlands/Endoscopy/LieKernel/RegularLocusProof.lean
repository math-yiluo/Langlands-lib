import Langlands.Endoscopy.LieKernel.Regular
import Langlands.Endoscopy.LieKernel.RegularLocal
import Langlands.Endoscopy.LieKernel.RegularAe

/-! # The regular locus of the Lie algebra -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

namespace RegularLocusProof

/-- The regular-locus statement follows from its conull clause on the Lie algebra: openness,
the conull clause on regular Lie centralizers and local conjugacy hold unconditionally. -/
theorem regularLocus_of_ae
    (h : ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F]
      (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
      ∀ dX : Measure (Space G), dX.IsAddHaarMeasure → ∀ᵐ x ∂dX, Regular G x) :
    RegularLocusStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG
  exact ⟨RegularLocal.isOpen_regular hG, h G hG, fun x hx =>
    ⟨fun dV hdV => RegularCartan.cartan_ae hG x hx dV hdV,
      RegularLocal.eventually_regular hG x hx⟩⟩

/-- The regular-locus statement: the regular locus of the rational Lie algebra is open and
conull, regular Lie centralizers are conull in their Cartan subspaces, and regular points are
locally conjugate into the regular part of a fixed Cartan subspace. -/
theorem regularLocus : RegularLocusStatement.{u} :=
  regularLocus_of_ae fun _ _ _ hG dX _ => RegularGeneric.ae_regular hG dX

end RegularLocusProof

end Langlands.Endoscopy.LieKernel
