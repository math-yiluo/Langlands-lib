import Langlands.Endoscopy.TwistedTransferFactor.Transporter
import Langlands.Endoscopy.Weighted.DiagramLieCoverLift
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison

/-! # Comparison in the preimage torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer GaloisPointComparison TransferFactor

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G}

local notation "K" => AlgebraicClosure F
local notation "R" => CommAlgCat.of F K
local notation "φ" => affinePointsTarget G (Iso.hom (adjointAt α p)) R

namespace SourceTorus
variable (B : SourceTorus α p)
local notation "i" => torusPoints F K B.A
local notation "j" => scTorusPoints F K B.A
local notation "r" => coverPoints F K B.A

theorem sc_injective : Function.Injective (j) := by
  have h : IsClosedSubgroup B.A.scInclusion :=
    isClosedSubgroup_subgroupIntersectionFst _ B.A.isMaximal.2.1
  have : Mono B.A.scInclusion.hom.hom := h.mono_overHom
  exact fun _ _ e => (cancel_mono B.A.scInclusion.hom.hom).mp e

private theorem torus_injective : Function.Injective (i) := by
  have : Mono B.A.inclusion.hom.hom := B.A.isMaximal.2.1.mono_overHom
  exact fun _ _ e => (cancel_mono B.A.inclusion.hom.hom).mp e

private theorem restrict_act (t : B.T) : i (B.act t) = φ (i t) := by
  change (t ≫ (CommGroupScheme.groupHom B.f).hom.hom) ≫ B.A.inclusion.hom.hom =
    (t ≫ B.A.inclusion.hom.hom) ≫ (adjointAt α p).hom.hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, B.square, Grp.comp_hom_hom, Category.assoc]

private theorem cover_lift (h : BarPoints G) :
    ∃ g t, h = B.liftPoint g t ∧ i t ∈ (center G).carrier _ := by
  obtain ⟨g, c, hc, he⟩ := B.A.isCover.exists_central_mul_lift h
  have le : center G ≤ SubgroupFunctor.range B.A.inclusion := by
    rw [← maximalTorusCentralizer F G B.A.isCover.isConnectedReductive _ _ B.A.isMaximal]
    exact center_le_torusCentralizer (T := B.A.torus) _
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp (le _ hc)
  change i t = c at ht
  exact ⟨g, t, by unfold liftPoint; rw [ht]; exact he, ht.symm ▸ hc⟩

private theorem compare_lift (q : rationalPoints G) (g : BarPoints B.A.cover) (t : B.T)
    (g' : BarPoints B.A.cover) (t' : B.T) (h : Carries α p q (B.liftPoint g t))
    (h' : Carries α p q (B.liftPoint g' t')) :
    ∃! u : B.Tsc, j u = g' * g⁻¹ ∧ B.act (t' * B.π u * t⁻¹) = t' * B.π u * t⁻¹ := by
  let x := B.liftPoint g t
  let y := B.liftPoint g' t'
  have hxy : x⁻¹ * φ x = y⁻¹ * φ y := h.trans h'.symm
  have fix : φ (y * x⁻¹) = y * x⁻¹ := by
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul.mp hxy.symm]
    group
  have hr := B.fixed _ ((mem_endomorphismFixedSubgroup _ _).mpr fix)
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hr
  change i s = y * x⁻¹ at hs
  have he : y * x⁻¹ = i t' * r (g' * g⁻¹) * (i t)⁻¹ := by
    dsimp only [x, y, liftPoint]
    rw [map_mul, map_inv, mul_inv_rev]
    group
  have hm : i (t'⁻¹ * s * t) = r (g' * g⁻¹) := by
    rw [map_mul, map_mul, map_inv, hs, he]
    group
  have hu : g' * g⁻¹ ∈ (SubgroupFunctor.range B.A.scInclusion).carrier _ := by
    rw [AlgebraicFundamentalGroup.Choice.scInclusion, range_subgroupIntersectionFst_eq_comap]
    exact SubgroupFunctor.mem_comap.mpr (SubgroupFunctor.mem_range.mpr ⟨_, hm⟩)
  obtain ⟨u, eu⟩ := SubgroupFunctor.mem_range.mp hu
  change j u = g' * g⁻¹ at eu
  refine ⟨u, ⟨eu, B.torus_injective ?_⟩, fun v hv => B.sc_injective (hv.1.trans eu.symm)⟩
  have hπ : i (B.π u) = r (j u) := scTorusPoints_square F K B.A u
  rw [B.restrict_act, map_mul (i), map_mul (i), hπ, eu, map_inv, ← he, fix]

end SourceTorus

theorem transporter : TransporterStatement.{u} := by
  intro F _ G α p
  refine ⟨?_, ?_, fun B => ⟨B.cover_lift, B.compare_lift⟩⟩
  · intro hG hα m
    obtain ⟨E⟩ := m.exists_enclosingTorus hG hα
    obtain ⟨f⟩ := E.exists_restriction hG hα
    obtain ⟨D, C, d, π, h⟩ := simplyConnectedDerivedCoverExistence F G hG
    refine ⟨⟨⟨E.T, E.t, E.maximal, D, C, d, π, h⟩, f.f, f.fac, ?_⟩⟩
    rw [← m.represents.2]
    exact SubgroupFunctor.range_le_of_factor (CommGroupScheme.groupHom E.j) E.fac
  · intro q h
    let e := rationalExtend F (AlgebraicClosure F) G
    let b := GroupScheme.baseChange (toAlgebraicClosure F)
    have eq : b.map (adjointAt α p).hom = b.map α.hom ≫
        ((b.obj G).innerIso (e p)).hom := by
      unfold b e
      rw [adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom,
        rationalExtend_eq_baseChangeBasePoint]
    unfold Carries
    rw [← baseChangeCoeffEquiv_map, ← map_inv, ← map_mul, EmbeddingLike.apply_eq_iff_eq]
    change h⁻¹ * (h ≫ (b.map (adjointAt α p).hom).hom.hom) = e (q * p⁻¹) ↔ _
    rw [eq, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
      map_mul, map_inv, ← mul_assoc, ← mul_assoc, mul_right_cancel_iff]
    rfl

end Langlands.Endoscopy.TwistedTransferFactor
