import Langlands.Ngo.Hitchin.SheetLoops
import Langlands.Ngo.Hitchin.TameIntegralBoundaryProof
import Langlands.Ngo.Hitchin.TameNormLoopProof

/-! # A single class map for the integral boundary and modifications -/

noncomputable section
universe u v w t e z
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.Endoscopy.ConnectedCentreDatum
open scoped CategoryTheory.MonObj CategoryTheory.Obj HenselianComponents

namespace Langlands.Ngo.Hitchin
open Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

attribute [local instance] NeutralKernel.Support.Disc.smoothModel
  NeutralKernel.Support.Disc.affineModel

/-- The full and neutral evaluations agree on loops from the connected source,
so one loop class map gives the integral boundary and the modification formula. -/
theorem tameSheetLoop : TameSheetLoopStatement.{u,v,w,t,e,z} := by
  intro k _ _ X Z _ _ _ _ _ _ _ p _ _ _ H _ _ D v₀ d y hy hpy
    J K V H' _ _ _ _ _ _ _ E G _ _ τ I _ U R b ρ C B _ i j₀ q A _ π j hj hq hsheet
  obtain ⟨u₀, hu, F, _, _, _, _, _, c, ζ, σ, h, s, T, l, f, r, β, hζ, hσ, hn, hs, hp,
    hpair, hf, hl, hr, ha₁, ha₀, hext, sec, hsur, hsec, hneutral⟩ := hsheet
  obtain ⟨ha, ⟨ev, he, hcomp⟩, hcol⟩ := d.loopRotationFixed E τ U b R.datum ρ l f r
    β h s.val.weightMap σ hf hl hpair hr C B i j₀
  let := discResidue k
  have hsec' (χ) : ev (sectionLoop (d.model H) (sec χ)) = tameCentre R s σ χ :=
    Subtype.ext ((he _).trans (hsec χ))
  have hneutral' (x) (hx : reductionComponent k (d.model H) x = 1) :
      tameNeutral c s.val.weightMap (ev (sectionLoop (d.model H) x)).val := by
    rw [he]
    exact hneutral x hx
  obtain ⟨val, hv, hrep⟩ := tameIntegralBoundary.{u,t,e,u,z} c ζ σ hζ hσ R π s hs hp
    (d.model H) ev sec hsur hsec' hneutral'
  refine ⟨val, hv, ?_⟩
  have hw : s.val.weightMap ^ Module.finrank (LaurentSeries k) F = 1 := by
    change R.datum.weylGroupRootRep s ^ _ = 1
    rw [← map_pow, hp, map_one]
  refine tameNormLoop X Z p D v₀ d y hy hpy J E u₀ hu U b i j B.norm q hj hq c ζ σ hσ h
    (d.loopValues E τ l f r u₀) hn (ha u₀) ha₁ ha₀ s.val.weightMap R.datum.flip.toPerfPair.toLinearMap
    ρ hw (fun n x => hpair x n) (d.loopCharacter E U b R.datum l f r B.inc)
    (hcol u₀) hext (cocharacterRep R π) val ?_
  intro x n hx
  rw [hcomp]
  exact (hrep _ _).mp hx

end Langlands.Ngo.Hitchin
