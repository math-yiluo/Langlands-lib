import Langlands.GroupScheme.Examples.HermitianRootSplitting
import Langlands.GroupScheme.Examples.HermitianRootWeilDynamics
import Langlands.GroupScheme.Reductive.SpecialLinearLieMatrix
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Rational.SubgroupIntersectionBaseChangeProperties
import Langlands.GroupScheme.Examples.HermitianRootReductive
import Langlands.GroupScheme.Torus.ExistenceProof

/-! # The Lie dimension of the quasi-split `SU_3`

The Lie algebra of `SL_n` over a field is the space of trace-zero `n × n` matrices, of dimension
`n ^ 2 - 1`. The quasi-split special unitary group `HermitianRoot.SchemeModel.groupScheme` of a
separable quadratic extension `L/k` becomes `SL` after base change to `L`, and the Lie dimension
does not change under field extension, so the group has Lie dimension `(m + 2) ^ 2 - 1` for `m`
middle indices; for `SU_3` (one middle index) this is `8`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- The base change of an affine group along a morphism of schemes is affine. -/
private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

namespace SpecialLinear

variable (n : Type) [Fintype n] [DecidableEq n] (k : Type u) [Field k]

/-- The Lie algebra of `SL_n` over a field is identified with the trace-zero matrices. -/
def lieMatrixTraceZeroEquiv :
    Additive (lieKernel (groupScheme n (CommRingCat.of k)) k) ≃ₗ[k]
      LinearMap.ker (Matrix.traceLinearMap n k k) :=
  LinearEquiv.ofBijective
    ((lieMatrix (n := n) (R := CommRingCat.of k) (A := k)).codRestrict _
      fun X => (LinearMap.mem_ker).2 (trace_lieMatrix X))
    ⟨fun X Y h => lieMatrix_injective (congrArg Subtype.val h), fun Y => by
      obtain ⟨X, hX⟩ := exists_lieMatrix_eq (R := CommRingCat.of k) (Y : Matrix n n k)
        (by have h := LinearMap.mem_ker.1 Y.2; rwa [Matrix.traceLinearMap_apply] at h)
      exact ⟨X, Subtype.ext hX⟩⟩

/-- The Lie dimension of `SL_n` over a field is `#n ^ 2 - 1`, for nonempty `n`. -/
theorem lieDimension_groupScheme [Nonempty n] :
    Lie.dimension (groupScheme n (CommRingCat.of k)) = Fintype.card n ^ 2 - 1 := by
  unfold Lie.dimension
  rw [(lieMatrixTraceZeroEquiv n k).finrank_eq]
  have hsurj : Function.Surjective (Matrix.traceLinearMap n k k) := by
    intro c
    obtain ⟨i⟩ := ‹Nonempty n›
    refine ⟨Matrix.diagonal (Pi.single i c), ?_⟩
    simp [Matrix.trace_diagonal]
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap n k k)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
    Module.finrank_matrix, Module.finrank_self, mul_one] at h
  rw [sq]
  omega

end SpecialLinear

namespace HermitianRoot.SchemeModel

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]
  {Middle : Type} [Fintype Middle] [DecidableEq Middle]
  (H : DiagonalForm (SU3Root.fieldInvolution k L) Middle) (w : Middle → Lˣ)
  (hw : ∀ i, (w i : L) = H.weight i)

/-- The weighted special unitary group has the Lie dimension of `SL` over the splitting field:
`(#Middle + 2) ^ 2 - 1`. -/
theorem lieDimension_groupScheme :
    Lie.dimension (groupScheme k L H w hw) = (Fintype.card Middle + 2) ^ 2 - 1 := by
  have : IsAffineHom (groupScheme k L H w hw).X.hom := isAffineHom_groupScheme k L H w hw
  have : Smooth (groupScheme k L H w hw).X.hom := smooth_groupScheme k L H w hw
  have hfield : Lie.dimension (baseChangeGroupScheme k L H w hw) =
      Lie.dimension (groupScheme k L H w hw) :=
    TorusExistence.finrank_lieKernel_baseChange (groupScheme k L H w hw) L
  rw [← hfield, Lie.dimension_eq_of_iso (splittingIso k L H w hw),
    SpecialLinear.lieDimension_groupScheme]
  simp only [Index, Fintype.card_sum, Fintype.card_unit]
  ring_nf

/-- The quasi-split `SU_3` (one middle index) has Lie dimension `8`. -/
theorem lieDimension_groupScheme_unit
    (H : DiagonalForm (SU3Root.fieldInvolution k L) Unit) (w : Unit → Lˣ)
    (hw : ∀ i, (w i : L) = H.weight i) :
    Lie.dimension (groupScheme k L H w hw) = 8 := by
  rw [lieDimension_groupScheme]
  simp

end HermitianRoot.SchemeModel

end Langlands.GroupScheme
