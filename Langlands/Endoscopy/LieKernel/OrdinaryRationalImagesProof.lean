import Langlands.Endoscopy.LieKernel.OrdinaryRationalImages
import Langlands.Endoscopy.LieKernel.OrdinaryRootRecovery
import Langlands.Endoscopy.LieKernel.OrdinaryChartDescent

/-! # Ordinary rows and rational images in the quasi-split group -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LieTrace StableToralClassProof OrdinaryRational
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace OrdinaryRational

variable {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K]
  [IsAlgClosure F K] [IsAlgClosed K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y : Space H} {z : Space S}

/-- Realize a row in the quasi-split group and match the resulting rational charts. -/
theorem charts_of_row (hS : IsConnectedReductive S) (hr : C.CarriesRoots) (hl : LiftsAction C)
    (hy : y ∈ C.Rows) : ∃ z, Nonempty (MatchedCharts C y z) := by
  obtain ⟨h, v, a, ha, hh, hv⟩ := hy
  let t := targetMap (CommGroupScheme.groupHom a.hom) K v
  obtain ⟨Y⟩ := PinnedChart.nonempty (p := C.pinH) (t := v) (x := y)
    (regular_source hr ha (v := v) hv) h hh
  obtain ⟨z, g, hg⟩ := OrdinaryToralRational.rational hS C.pinS C.split.1 t hv
    (stable_target hl ha Y)
  obtain ⟨Z⟩ := PinnedChart.nonempty (p := C.pinS) (t := t) (x := z) hv g hg
  exact ⟨z, ⟨⟨a, ha, v, Y, Z⟩⟩⟩

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- A stable conjugation of the source preserves the pinned coordinate and the target chart. -/
theorem MatchedCharts.stable_source (D : MatchedCharts C y z) {y' : Space H}
    (hy' : y' ∈ stable H K y) : Nonempty (MatchedCharts C y' z) := by
  obtain ⟨h, hh⟩ := hy'
  have hH : IsConnectedReductive H :=
    IsConnectedReductive.of_fieldExtension C.pinH.isConnectedReductive
  have hg : adjoint H K (D.Y.g⁻¹ * h⁻¹) (GeometricLie.extend K H y').val = Additive.ofMul
      (kernelBaseChangeEquiv F K H K (targetMap C.pinH.toSplitPinning.inclusion K D.v)) := by
    rw [adjoint_mul_apply, ← hh, adjoint_inv_apply]
    exact (geometricPoint_iff D.Y.R D.Y.conj D.v).mp D.Y.point
  obtain ⟨Y⟩ := PinnedChart.nonempty (p := C.pinH) (t := D.v) (x := y')
    (D.Y.regular hH) (D.Y.g⁻¹ * h⁻¹) hg
  exact ⟨⟨D.a, D.ha, D.v, Y, D.Z⟩⟩

end OrdinaryRational

/-- Root compatibility, rational realization of the rows, and invariance of each rational
image under stable conjugation in the endoscopic Lie algebra. -/
theorem ordinaryRationalImages : OrdinaryRationalImagesStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ _hG hS hH C ψ P R Q hc h₀
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : IsGalois F K := IsAlgClosure.isGalois F K
  obtain ⟨y₀, z₀, ⟨A₀⟩⟩ := h₀
  have hr := OrdinaryRootRecovery.carriesRoots hS hH hc A₀
  obtain ⟨D₀, b, hb⟩ := MatchedCharts.of_image A₀
  have hl := D₀.lifts hr b hb
  refine ⟨hr, fun y => ⟨fun hy => ?_, ?_⟩, ?_⟩
  · obtain ⟨z, ⟨D⟩⟩ := charts_of_row hS hr hl hy
    exact ⟨z, D.image hS hl⟩
  · rintro ⟨z, ⟨A⟩⟩
    obtain ⟨D, -⟩ := MatchedCharts.of_image A
    exact D.mem_rows hS
  · intro y z A y' hy'
    obtain ⟨D, -⟩ := MatchedCharts.of_image A
    obtain ⟨D'⟩ := D.stable_source hy'
    exact D'.image hS hl

end Langlands.Endoscopy.LieKernel
