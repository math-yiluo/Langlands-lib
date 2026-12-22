import Langlands.Ngo.Hitchin.PicardReductionGeometry
import Langlands.Ngo.Hitchin.CameralPicardDefectProof

/-! # Computing the affine rank from the geometric cameral defect -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v w z
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AbelianScheme
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

theorem cameralPicardRank : CameralPicardRankStatement.{u,v,w,z} := by
  intro k _ X _ _ _ ι _ M N _ _ _ _ _ _ P _ β hk Θ _ _ ρ act B δ E H R _ _ s F hs ht hf
    D A a σ hπ hσ
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro rs U Δ J₀ Ω _ _ b p t Y J K j hd hp L Q hQ hred
  obtain ⟨hdef, R', hR'⟩ :=
    cameralPicardDefectAndSmooth k X β hk B E H R s F hs ht hf D A a σ hπ hσ Ω b j hd hp
  obtain ⟨hJ,hK,_,hKs,_⟩ := hd
  obtain ⟨c⟩ := PicardKernelComparison.of_finiteEtale L Q R' hR' hQ hred
  obtain ⟨a₀,hL⟩ := (picardAffineRankComparison Ω Y J K j L Q R' c (Δ Ω b)).mp hdef
  refine ⟨⟨⟨K,j,L,Q,R',c,hdef⟩⟩,⟨L,a₀,hL⟩,a₀,hL,?_⟩
  intro x _ E' hE'
  exact hE'.ranks hL

end Langlands.Ngo.Hitchin
