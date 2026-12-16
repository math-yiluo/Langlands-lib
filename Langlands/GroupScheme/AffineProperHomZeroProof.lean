import Langlands.GroupScheme.AffineProperHomZero
import Langlands.GroupScheme.AlgClosedNormalQuotientExistenceProof
import Langlands.GroupScheme.AffineQuotientReduction
import Langlands.GroupScheme.FiniteTypeMonomorphismProof
import Langlands.GroupScheme.FppfHomDescent
import Langlands.GroupScheme.FppfQuotientTargetSmooth
import Langlands.GroupScheme.MatrixRepresentation.UnipotentQuotient
import Langlands.AlgebraicGeometry.ProperConnectedAffineConstancy

/-! # Vanishing via the affine quotient by the kernel -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- The quotient by the full kernel embeds as a closed subgroup of the proper
target. Its identity map is thus constant, as the quotient is also affine. -/
theorem affineProperHomZero : AffineProperHomZeroStatement.{u} := by
  intro k _ _ G H hG ha hc hH f
  obtain ⟨Q, q, hQa, hQft, hq⟩ :=
    algClosedNormalQuotientExistence k G (kernel f) (kernelι f) ha inferInstance
      (kernelι_isClosedImmersion f) (HopfPrimitive.isNormal_range_kernelι f)
  have : Smooth Q.X.hom := hq.smooth_target
  obtain ⟨hqf, hqs, hqp, hk⟩ := hq
  have : ConnectedSpace Q.X.left := hqs.surj.connectedSpace q.hom.hom.left.continuous
  -- One inclusion of kernels gives the factorization, the other gives monicity.
  obtain ⟨d, hd, _⟩ := FppfHomDescent.existsUnique_hom q f
    (AffineQuotient.kernelι_comp_eq_zero hk.le)
  have : QuasiCompact (q.hom.hom.left ≫ Q.X.hom) := by
    rw [Over.w q.hom.hom]
    infer_instance
  have : QuasiCompact q.hom.hom.left := QuasiCompact.of_comp _ Q.X.hom
  have : Mono d.hom.hom := FpqcHomDescent.mono_of_kernel_range_le q f d hd hk.ge
  have : Mono d.hom.hom.left := Over.mono_left_of_mono _
  have : IsClosedImmersion d.hom.hom.left := finiteTypeMonomorphism k Q H d
  have : IsProper Q.X.hom := by
    rw [← Over.w d.hom.hom]
    infer_instance
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have : _root_.AlgebraicGeometry.IsReduced Q.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ Q.X.hom
  -- Evaluate the identity map of the affine quotient at its unit section.
  have hid : (𝟙 Q.X : Q.X ⟶ Q.X) = 1 := by
    apply Over.OverMorphism.ext
    have h := Langlands.AlgebraicGeometry.affineMap_eq_constant_of_proper_connected_reduced
      Q.X.hom η[Q.X].left η[Q.X].w (𝟙 Q.X.left)
    rw [Category.comp_id] at h
    exact h
  rw [← hd]
  apply (Grp.forget _).map_injective
  change q.hom.hom ≫ d.hom.hom = 1
  rw [← Category.id_comp d.hom.hom, hid, MonObj.one_comp, MonObj.comp_one]

end Langlands.GroupScheme
