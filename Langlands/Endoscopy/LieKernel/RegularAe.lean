import Langlands.Endoscopy.LieKernel.RegularGenericCentralizer
import Langlands.Endoscopy.LieKernel.RegularCartanConull

/-! # Almost every point of the rational Lie algebra is regular -/

noncomputable section

universe u

open CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.Endoscopy.Weighted.RationalLie
open scoped TensorProduct Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.LieKernel.Instances

namespace Langlands.Endoscopy.LieKernel.RegularGeneric

section Roots

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 13000 in
set_option maxHeartbeats 1000000 in
/-- If the tangent centralizer of `dt(v)` is contained in the image of `dt` for a rational
maximal torus `t`, then no root of `t` over a separable closure vanishes on `v`. -/
theorem rootValue_ne_zero_of_elementCentralizerLie (K : Type u) [Field K] [Algebra F K]
    [IsSepClosure F K] (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.X.hom] (t : S.toGrp ⟶ G)
    (ht : IsMaximalTorus t) (v : lieKernel S.toGrp F)
    (hker : elementCentralizerLie G (targetMap t F v) ≤ LinearMap.range (targetMapLinear t F)) :
    ∀ i, (Lie.characterValue ((RegularCartan.pinning K hG t ht).toSplitPinning.rootDatum.root i)
      ((Lie.kernelBaseChangeEquiv F K S.toGrp K).symm
        (lieKernelMap S.toGrp (Algebra.ofId F K) v)).val : DualNumber K).snd ≠ 0 := by
  intro i hi
  let P := RegularCartan.pinning K hG t ht
  have : Smooth S.X.hom := ht.1.smooth
  have : LocallyOfFiniteType S.X.hom := inferInstance
  have hα : P.toSplitPinning.rootDatum.root i ∈ roots P.toSplitPinning.inclusion := by
    have h := P.isRootDatum.2.1
    change Set.range P.toSplitPinning.rootDatum.root = roots P.toSplitPinning.inclusion at h
    rw [← h]
    exact ⟨i, rfl⟩
  obtain ⟨w, hw, hw0⟩ := RegularCartan.exists_rootVector (K := K) hG t ht i
  have hb := RegularCartan.scalarExtension_bracket (K := K) hG t ht v hw
  rw [hi, zero_smul] at hb
  exact hw0 (RegularGenericCentralizer.eq_zero_of_mem_weightSpace_of_lie_eq_zero t
    P.isSplitTorus (Additive.ofMul (targetMap t F v)) hker hα.1 hw hb)

end Roots

section Measure

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- For every additive Haar measure on the rational Lie algebra of a connected reductive group
over a nonarchimedean local field of characteristic zero, almost every point is regular: it has
nonzero `lieDiscriminant` and its group centralizer is represented by a maximal torus. -/
theorem ae_regular [CharZero F] (hG : IsConnectedReductive G) (dX : Measure (Space G))
    [dX.IsAddHaarMeasure] : ∀ᵐ x ∂dX, Regular G x := by
  filter_upwards [ae_exists_maximalTorus hG dX] with x hx
  obtain ⟨hD, T, _, j, hj, ⟨u, rfl⟩, hker⟩ := hx
  refine ⟨hD, T, j, hj, ?_⟩
  exact RegularCartan.centralizer_eq (SeparableClosure F) hG j hj u.toMul
    (rootValue_ne_zero_of_elementCentralizerLie (SeparableClosure F) hG j hj u.toMul hker.le)

end Measure

end Langlands.Endoscopy.LieKernel.RegularGeneric
