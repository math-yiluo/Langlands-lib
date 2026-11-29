import Langlands.Covering.KazhdanPatterson.BruhatTorus
import Langlands.GroupTheory.ExtensionCentralPushout
import Mathlib.GroupTheory.GroupExtension.Basic

/-! # Comparing quotient and cocycle coordinates of a central pushout -/

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension
attribute [local instance] trivialCoefficientAction

variable {G A : Type*} [Group G] [CommGroup A]

/-- The exact sequence of the extension in central cocycle coordinates. -/
def groupExtension (σ : CentralTwoCocycle G A) : GroupExtension A σ.Extension G where
  inl := inl σ
  rightHom := projection σ
  inl_injective := inl_injective σ
  range_inl_eq_ker_rightHom := range_inl_eq_ker_projection σ
  rightHom_surjective := projection_surjective σ

end Langlands.CentralTwoCocycle

namespace Langlands.GroupExtensionPushout

open GroupTheory
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

universe u v w

variable {G A : Type u} {W : Type v} {K : Type w} [Group G] [CommGroup A] [Group W] [Group K]
  (S : GroupExtension K W G)

private noncomputable def kernelEquiv : K ≃* S.rightHom.ker :=
  (S.inl.ofInjective S.inl_injective).trans (MulEquiv.subgroupCongr S.range_inl_eq_ker_rightHom)

private theorem kernelEquiv_apply_val (k : K) : (kernelEquiv S k).val = S.inl k := rfl

variable (j : K →* Subgroup.center A) (hS : S.inl.range ≤ Subgroup.center W)
  (s : Section S.rightHom)

include hS in
private theorem kernel_le_center : S.rightHom.ker ≤ Subgroup.center W :=
  S.range_inl_eq_ker_rightHom ▸ hS

private noncomputable def coefficientFromKernel : S.rightHom.ker →* A :=
  (Subgroup.center A).subtype.comp (j.comp (kernelEquiv S).symm.toMonoidHom)

private theorem coefficientFromKernel_apply (k : K) :
    coefficientFromKernel S j (kernelEquiv S k) = j k := by
  change (j ((kernelEquiv S).symm (kernelEquiv S k)) : A) = _
  rw [MulEquiv.symm_apply_apply]

/-- The cocycle of a section with its factor set mapped along the pushout coefficient map. -/
noncomputable def quotientPushoutCocycle : CentralTwoCocycle G A :=
  s.centralCocycle (coefficientFromKernel S j) (kernel_le_center S hS)

/-- For commutative new coefficients the quotient pushout and the section cocycle
give equivalent group extensions. -/
noncomputable def quotientPushoutEquivCocycle :
    (centralPushoutExtension S hS j).Equiv (quotientPushoutCocycle S j hS s).groupExtension := by
  let σ := quotientPushoutCocycle S j hS s
  let f : W →* σ.Extension :=
    s.centralPushoutHom (coefficientFromKernel S j) (kernel_le_center S hS)
  have hcomm (a : A) (w : W) : Commute (inl σ a) (f w) :=
    ((Subgroup.mem_center_iff.mp (σ.inl_mem_center a)) (f w)).symm
  have hagree : (inl σ).comp ((Subgroup.center A).subtype.comp j) = f.comp S.inl := by
    apply MonoidHom.ext
    intro k
    change inl σ (j k) = f (S.inl k)
    rw [← kernelEquiv_apply_val S k]
    change inl σ (j k) = s.centralPushoutHom (coefficientFromKernel S j)
      (kernel_le_center S hS) (kernelEquiv S k)
    rw [Section.centralPushoutHom_kernel, coefficientFromKernel_apply]
    rfl
  let m := centralPushoutLift S hS j (inl σ) f hcomm hagree
  apply GroupExtension.Equiv.ofMonoidHom m
  · exact centralPushoutLift_comp_inl S hS j (inl σ) f hcomm hagree
  · apply centralPushout_hom_ext (S := S) (hS := hS) (j := j)
    · ext a
      change projection σ (m (centralPushoutInl S hS j a)) = _
      rw [show m (centralPushoutInl S hS j a) = inl σ a from
        DFunLike.congr_fun (centralPushoutLift_comp_inl S hS j (inl σ) f hcomm hagree) a]
      exact (NormalizedTwoCocycle.Extension.projection_inl σ a).trans
        ((centralPushoutExtension S hS j).rightHom_inl a).symm
    · ext w
      change projection σ (m (centralPushoutFromOld S hS j w)) = _
      rw [show m (centralPushoutFromOld S hS j w) = f w from
        DFunLike.congr_fun (centralPushoutLift_comp_fromOld S hS j (inl σ) f hcomm hagree) w]
      rfl

end Langlands.GroupExtensionPushout
