import Langlands.Global.FiniteCocenterSurjectivity
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Global.InfinitePlaceIwasawaBaseChange
import Langlands.GroupScheme.SimplyConnected.LocalQuotientSurjectivity
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralTorusGeometry
import Langlands.GroupScheme.AntiAffineQuotientAssembly
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.AbelianScheme.KernelBaseChange

/-! # Surjectivity onto the cocenter at the finite places: proof -/

noncomputable section

namespace Langlands.Global

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

/-- **Surjectivity onto the cocenter at the finite places.** The quotient map is base changed to
the completion `F_v`; there it is a smooth surjection whose kernel, the base change of the simply
connected derived subgroup, is simply connected, so it is surjective on `F_v`-points by the
vanishing of `H¹(F_v, -)` for simply connected groups. -/
theorem finiteCocenterSurjectivity : FiniteCocenterSurjectivityStatement := by
  intro F _ _ G D d hG hd hD C q hC hq v
  let := FiniteCompletion.valuativeRel v
  have := FiniteCompletion.isNonarchimedeanLocalField v
  let b := Spec.algebraMap F (FiniteCompletion F v)
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine C.X.left := SplittingAssembly.isAffine_of_isTorus C hC
  have hrep : (SubgroupFunctor.range d).IsRepresentedBy d := hd.2 ▸ hd.isRepresentedBy
  let : QuasiCompact q.hom.hom.left := inferInstance
  let : Smooth q.hom.hom.left :=
    hq.smooth_of_smooth_kernel hrep hD.isSemisimple.isConnectedReductive.smooth
  let : Surjective q.hom.hom.left := hq.2.1
  have hK : GroupScheme.IsSimplyConnected (GroupScheme.kernel q) :=
    GroupScheme.IsSimplyConnected.of_iso (hq.kernelIso hrep).symm hD
  -- the base change to the completion
  let qv := (GroupScheme.baseChange b).map q
  let : Smooth qv.hom.hom.left := MorphismProperty.overPullbackMap (P := @Smooth) b q.hom.hom ‹_›
  let : Surjective qv.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) b q.hom.hom ‹_›
  let : IsAffine ((GroupScheme.baseChange b).obj G).X.left := by
    change IsAffine (pullback G.X.hom b)
    infer_instance
  let : IsAffine ((GroupScheme.baseChange b).obj C).X.left := by
    change IsAffine (pullback C.X.hom b)
    infer_instance
  have hKv : GroupScheme.IsSimplyConnected (GroupScheme.kernel qv) :=
    GroupScheme.IsSimplyConnected.of_iso (kernelBaseChangeIso b q).symm
      (isSimplyConnectedFieldExtension F (FiniteCompletion F v) (GroupScheme.kernel q) hK)
  have hsurj := affinePointsTarget_surjective_of_simplyConnected_kernel qv hKv
  -- transport back along the base-change comparison of points
  intro y
  obtain ⟨x, hx⟩ := hsurj
    (affinePointsBaseChangeMulEquiv F (FiniteCompletion F v) (FiniteCompletion F v) C y)
  refine ⟨(affinePointsBaseChangeMulEquiv F (FiniteCompletion F v)
    (FiniteCompletion F v) G).symm x, ?_⟩
  apply (affinePointsBaseChangeMulEquiv F (FiniteCompletion F v) (FiniteCompletion F v) C).injective
  change affinePointsBaseChangeMulEquiv F (FiniteCompletion F v) (FiniteCompletion F v) C
    (G.affinePointsTarget q (CommAlgCat.of F (FiniteCompletion F v)) _) = _
  rw [affinePointsBaseChangeMulEquiv_target, MulEquiv.apply_symm_apply]
  exact hx

end Langlands.Global
