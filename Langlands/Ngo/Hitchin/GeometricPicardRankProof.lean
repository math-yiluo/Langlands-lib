import Langlands.Ngo.Hitchin.GeometricPicardRank
import Langlands.Ngo.Hitchin.UnframedPicardModelProof
import Langlands.Ngo.Hitchin.FramingProjectionProof
import Langlands.Ngo.Hitchin.PicardReductionCoverProof
import Langlands.Ngo.Hitchin.PicardReductionGeometry
import Langlands.Ngo.Hitchin.PicardAffineRankIffProof
import Langlands.Ngo.Hitchin.CameralPicardDefectProof
import Langlands.Ngo.DeltaStrataProof

/-! # From the normalized centralizer to the rank on a geometric chart -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
universe u v w z
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AbelianScheme
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

theorem geometricPicardRank : GeometricPicardRankStatement.{u,v,w,z} := by
  intro prem k _ X _ _ _ ι _ M N _ _ _ _ _ _ P _ β hk Θ _ _ ρ act B δ E H R _ _ s F hs ht hf
    D A a σ hπ hσ
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro rs U Δ J₀ _ _ Z r hinv Ω _ _ z b p t Y J K j hd hp hsec hconst Q hQ
  obtain ⟨hdef, N', hN⟩ :=
    cameralPicardDefectAndSmooth k X β hk B E H R s F hs ht hf D A a σ hπ hσ Ω b j hd hp
  obtain ⟨hJ,hK,hJs,hKs,hiso,_⟩ := hd
  have hne : (regularOpen X rs p : Set (family X (Over.mk t)).left).Nonempty := by
    have hw : IsLocalRing.closedPoint Ω ∈ genericallyRegular X rs p := by
      unfold p FramedFibre.special
      rw [genericallyRegular_pullback, genericallyRegular_regularParameter]
      trivial
    obtain ⟨y, hy, -⟩ := (mem_genericallyRegular X rs p _).mp hw
    exact ⟨y, hy⟩
  have : SmoothOfRelativeDimension 1 Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst t X.hom))
  have : IsProper Y.hom := inferInstanceAs (IsProper (Limits.pullback.fst t X.hom))
  have : GeometricallyConnected Y.hom :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.fst t X.hom))
  obtain ⟨L⟩ := (unframedPicardOfComparison Y J j (regularOpen X rs p) hne hiso hsec).2 prem
  have red := picardReductionCover Ω Y J K j hconst
  have h : ∃ d, HasGlobalDefect Y j d := ⟨_, hdef⟩
  have heq : globalDefect Y j h = Δ Ω b := (globalDefect_eq_iff h _).mpr hdef
  obtain ⟨c⟩ := PicardKernelComparison.of_finiteEtale L Q N' hN hQ (red L Q)
  have hr := picardAffineRankIff Ω Y J K j L Q N' c
  refine ⟨⟨h, heq⟩, (hr _).mp hdef, ?_, ?_⟩
  · intro d
    refine ((deltaGeometricPoint _ Δ hinv).2.2 Z r Ω z d).trans ?_
    change Δ Ω b = d ↔ _
    rw [← heq, globalDefect_eq_iff h d]
    exact hr d
  · intro L'
    obtain ⟨c'⟩ := PicardKernelComparison.of_finiteEtale L' Q N' hN hQ (red L' Q)
    obtain ⟨a₀,hL⟩ := (picardAffineRankComparison Ω Y J K j L' Q N' c' (Δ Ω b)).mp hdef
    refine ⟨red L' Q, a₀, hL, ?_⟩
    intro x hx E'
    have hfr := framingProjection_of_mem X J₀ p x j (regularOpen X rs p) hiso hx hconst L' E'
    exact ⟨hfr, hfr.ranks hL⟩

end Langlands.Ngo.Hitchin
