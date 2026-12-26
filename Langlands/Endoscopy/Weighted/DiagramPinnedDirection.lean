import Langlands.Endoscopy.Weighted.DiagramWeylMove
import Langlands.Endoscopy.Weighted.DiagramFixedSubtorus
import Langlands.Endoscopy.Cover.PinnedFixedBruhat
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction

/-! # The fixed regular cocharacter of a reference pinning -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.DiagramReference
open GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Split

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (p : SplitPinning G) (c : T ≅ p.torus)

/-- The sum of the positive coroots, written on the reference torus. -/
def pinnedDirection : cocharacterLattice T :=
  p.positiveCorootSum ≫ c.inv

theorem pinnedDirection_comp :
    CommGroupScheme.groupHom (pinnedDirection p c) ≫
      (CommGroupScheme.groupIso c).hom ≫ p.inclusion = p.positiveCorootGm := by
  change (CommGroupScheme.groupHom p.positiveCorootSum ≫ (CommGroupScheme.groupIso c).inv) ≫
    (CommGroupScheme.groupIso c).hom ≫ p.inclusion = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem pinnedDirection_centralizer :
    torusCentralizer p.positiveCorootGm =
      SubgroupFunctor.range ((CommGroupScheme.groupIso c).hom ≫ p.inclusion) := by
  rw [SubgroupFunctor.range_iso_comp, torusCentralizer_gm_eq_dynamicCentralizer,
    SplitPinning.positiveCorootGm,
    genericCentralizer k G p.isConnectedReductive p.torus p.inclusion
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) p.positiveCorootSum
      p.isGenericCocharacter_positiveCorootSum,
    maximalTorusCentralizer k G p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus]

end Split

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The pinning alone supplies the fixed regular direction needed in the
diagram construction, with equality of subgroup functors. -/
theorem HasPinning.fixedRegularDirection (hp : D.HasPinning) :
    HasFixedRegularDirection D.t D.α := by
  let := D.redG.isAffineHom
  let : IsAffineHom ((𝔹).obj D.G).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd D.G.X.hom (algebraBaseMap F Ω)))
  obtain ⟨p, θ, c, hθ, hc⟩ := hp
  have hm : Mono ((𝔹).map D.t).hom.hom :=
    (D.maxT.2.1.baseChange (algebraBaseMap F Ω)).mono_overHom
  have ht : (CommGroupScheme.groupIso c).hom ≫ p.inclusion = (𝔹).map D.t := hc
  have hν := pinnedDirection_comp p c
  rw [ht] at hν
  refine ⟨pinnedDirection p c, ?_, hm, ?_⟩
  · have hs := congrArg (𝔹).map D.restrict
    rw [Functor.map_comp, Functor.map_comp] at hs
    have hfix := θ.positiveCorootGm_comp
    rw [hθ] at hfix
    change p.positiveCorootGm ≫ (𝔹).map D.θ.asIso.hom = _ at hfix
    have he : (CommGroupScheme.groupHom (pinnedDirection p c) ≫ (𝔹).map D.α.asIso.hom) ≫
        (𝔹).map D.t = CommGroupScheme.groupHom (pinnedDirection p c) ≫ (𝔹).map D.t := by
      rw [Category.assoc, ← hs, ← Category.assoc, hν, hfix]
    apply Grp.hom_ext
    rw [← cancel_mono ((𝔹).map D.t).hom.hom, ← Grp.comp_hom_hom, he, Grp.comp_hom_hom]
  · rw [hν, pinnedDirection_centralizer p c, ht]

end Langlands.Endoscopy.Weighted.DiagramReference
