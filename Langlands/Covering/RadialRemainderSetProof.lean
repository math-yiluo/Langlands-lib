import Langlands.Covering.RadialRemainderSetStatement
import Langlands.Global.AdelicLocalFinitenessChamberCoordinates
import Langlands.Global.AdelicChamberFromRootLeviBounds

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold NNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Automorphic.GroupSchemeFunctions
  Langlands.LinearAlgebra.RationalSpan
open AdelicGroupPoints AdelicSubgroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors
  RepresentationGrowth WeightedSiegel
open CoverStandardRadicalLifts

set_option maxHeartbeats 3000000

theorem radialRemainderSet : RadialRemainderSetStatement.{u,v} := by
  classical
  intro F _ _ G _ _ _ T i nu hred hi hnu E _ _ _ π σ d N hG hcalc rho hπ hσ hN P B₀
  obtain ⟨T₀, j, hS⟩ := exists_siegelAlgebraicSetup_of_generic F i nu hred hi hnu
  obtain ⟨K₀, _, W, hKc, _, _, _, _, hW, hW1, hcov⟩ :=
    exists_compact_openSubgroup_finite_cover F G hred T i nu T₀ j hS
  obtain ⟨C, t, _, hcover⟩ :=
    exists_rational_mul_mem_weakSiegelProduct_mul F G hred T i nu T₀ j hS K₀ hKc W hW hW1 hcov
  let D := canonicalStandardFactors F G T i nu
  let S₀ := weakSiegelProduct F G T i nu D C T₀ j t
  let S₁ : Set E := π ⁻¹' ((S₀ * W) ∩ normOneSubgroup F G)
  obtain ⟨lifts⟩ := nonempty_coverStandardRadicalLifts P hπ hσ
  have hT₀ : IsSplitTorus T₀.toGrp := by
    obtain ⟨_, _, _, _, ht₀, _⟩ := hS.2.2.2.2.2.2.2.1
    exact ht₀.1.1
  have hspan : ratSpan
      (((fun a : characterLattice P.T => j ≫ a) '' simpleRelativeRoots P.i P.ν) ∪ ∅) = ⊤ := by
    rw [Set.union_empty]
    exact ratSpan_restrict_simpleRelativeRoots_eq_top relativeRootNegation relativeCharacterRootComplement
      hred hS
  let Ω := compactPrefix F G T i nu D C
  let K := π ⁻¹' ((C.compactSubgroup : Set (AdelicGroupPoints F G)) * W)
  have hΩ : IsCompact Ω := isCompact_compactPrefix F G T i nu D C
  have hK : IsCompact K :=
    hπ.isProperMap.isCompact_preimage (C.compact_compactSubgroup.mul hW.isCompact)
  have hΩP : Ω ⊆ (map F (P.P B₀) G (P.p B₀)).toMonoidHom.range := by
    rintro _ ⟨_, ⟨n, _, rfl⟩, _, ⟨md, _, rfl⟩, rfl⟩
    exact (standardParabolicImage F G T i nu).mul_mem
      (standardUnipotentImage_le_parabolic F G T i nu ⟨n, rfl⟩)
      (standardLeviImage_le_parabolic F G T i nu ⟨md.val, rfl⟩)
  obtain ⟨Ωf, hΩf, hSf⟩ :=
    exists_isCompact_finite_weakSiegelProduct F G T i nu T₀ j hT₀ D C t
  let Y := Ωf * (finite F G '' W)
  have hY : IsCompact Y := hΩf.mul (hW.isCompact.image (finite F G).continuous)
  let S : Set (E × Option P.top.val) := {z | z.1 ∈ S₁ ∧
    ∃ p : E, π p ∈ Ω ∧ ∃ a ∈ PositiveRealTorus.weakSimpleRootChamber F T₀ T j G i nu t,
      ∃ a' : E, π a' = positiveMap F G T i T₀ j a ∧ ∃ k ∈ K, p * a' * k = z.1 ∧
        ∀ u, rootLog j P.top a u ≤ rootLog j P.top a z.2}
  have htags (x : E) (hx : x ∈ S₁) : ∃ s, (x,s) ∈ S := by
    obtain ⟨y, hy, w, hw, hprod⟩ := hx.1
    change y ∈ (Ω * (positiveMap F G T i T₀ j ''
      PositiveRealTorus.weakSimpleRootChamber F T₀ T j G i nu t)) * C.compactSubgroup at hy
    obtain ⟨_, ⟨p, hp, _, ⟨a, ha, rfl⟩, rfl⟩, k, hk, rfl⟩ := hy
    obtain ⟨p', hp'⟩ := hπ.surjective p
    obtain ⟨a', ha'⟩ := hπ.surjective (positiveMap F G T i T₀ j a)
    let k' := (p' * a')⁻¹ * x
    have hx' : p' * a' * k' = x := mul_inv_cancel_left ..
    have hk' : k' ∈ K := by
      change π ((p' * a')⁻¹ * x) ∈ (C.compactSubgroup : Set (AdelicGroupPoints F G)) * W
      rw [map_mul, map_inv, map_mul, hp', ha', ← hprod]
      change (p * positiveMap F G T i T₀ j a)⁻¹ *
        (p * positiveMap F G T i T₀ j a * k * w) ∈ (C.compactSubgroup : Set (AdelicGroupPoints F G)) * W
      rw [mul_assoc (p * _) k w, inv_mul_cancel_left]
      exact ⟨k, hk, w, hw, rfl⟩
    obtain ⟨s,hs⟩ := exists_largest_rootLog j P.top a
    exact ⟨s, hx, p', hp' ▸ hp, a, ha, a', ha', k', hk', hx', hs⟩
  let M := (fun m : normOneSubgroup F D.levi => map F D.levi G D.leviInclusion m) '' C.omegaM
  have hM : IsCompact M := C.compact_omegaM.image
    ((map F D.levi G D.leviInclusion).continuous.comp continuous_subtype_val)
  let B := M * ((C.compactSubgroup : Set (AdelicGroupPoints F G)) * W)
  refine ⟨lifts, S, π ⁻¹' B, ⟨fun _ _ hx => hx.1.2, ?_, ?_⟩,
    hπ.isProperMap.isCompact_preimage (hM.mul (C.compact_compactSubgroup.mul hW.isCompact)), ?_⟩
  · intro x hx
    obtain ⟨q, hq⟩ := hcover (⟨π x, hx⟩ : normOneSubgroup F G)
    let q' : rationalSubgroup F G := ⟨AdelicGroupPoints.rational F G q, ⟨q, rfl⟩⟩
    refine ⟨q', htags _ ?_⟩
    change π (σ q' * x) ∈ (S₀ * W) ∩ normOneSubgroup F G
    rw [map_mul, hσ q']
    exact ⟨hq, (normOneSubgroup F G).mul_mem (rationalNormOne F G q).property hx⟩
  · intro f hf hfR R hR hGrowth m
    obtain ⟨L,hL,hfL⟩ := hf.2.2
    obtain ⟨c, hc, hdecay⟩ := lifts.chamberRemainder_decay j hG hcalc rho hπ hσ hT₀ hN
      P.top ∅ hspan t 0 le_rfl Ω K hΩ hK hΩP Y hY L hL f hf hfR hfL R hR hGrowth m
    refine ⟨c, hc, fun x s hx => ?_⟩
    obtain ⟨hx, p, hp, a, ha, a', ha', k, hk, heq, hs⟩ := hx
    obtain ⟨y, hy, w, hw, hprod⟩ := hx.1
    have hfy : finite F G (π x) ∈ Y := by
      rw [← hprod, map_mul]
      exact ⟨_, hSf y hy, _, ⟨w, hw, rfl⟩, rfl⟩
    change p * a' * k = x at heq
    rw [← heq] at hfy ⊢
    exact hdecay p hp a ha (fun _ h => h.elim) (fun _ h => (h.2 h.1).elim) a' ha' k hk hfy s hs
  · rintro x s ⟨_, p, hp, a, _, a', ha', k, hk, heq, _⟩
    change p * a' * k = x at heq
    obtain ⟨_, ⟨n, _, rfl⟩, _, ⟨m, hm, rfl⟩, hp⟩ := hp
    let u : adelicPoints F G (standardUnipotent P.i P.ν B₀.val) :=
      ⟨_, unipotent_mem_standard F G T i nu D n⟩
    let z := map F T₀.toGrp T.toGrp (CommGroupScheme.groupHom j) a.val
    have hz : z ∈ PositiveRealTorus.intrinsicSubgroup F T :=
      PositiveRealTorus.map_intrinsicSubgroup_le F T₀ T j ⟨a.val, a.property, rfl⟩
    have haz : π a' = map F T.toGrp G i z := by
      rw [ha']
      change map F T₀.toGrp G (CommGroupScheme.groupHom j ≫ i) a.val = _
      rw [map_comp_apply_of_hom]
    have ha : π a' ∈ positiveCentralTorusPoints P.T P.i (P.l B₀ ≫ P.p B₀) := by
      rw [haz]
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      change map F T.toGrp G i z ∈ Subgroup.centralizer (Set.range (map F _ G
        (Standard.leviToParabolic i nu ∅ ≫ Standard.parabolicHom i nu ∅)))
      rw [Standard.leviToParabolic_comp, Subgroup.mem_centralizer_iff]
      rintro _ ⟨b, rfl⟩
      exact (hS.commute_torus_minimalLevi F G T i nu T₀ j z b).symm.eq
    let k' := (lifts.lift B₀ u * a')⁻¹ * x
    refine ⟨u, ⟨a', ha⟩, k', ?_, mul_inv_cancel_left ..⟩
    have hc : map F D.levi G D.leviInclusion m.val * π a' =
        π a' * map F D.levi G D.leviInclusion m.val := by
      rw [haz]
      exact (hS.commute_torus_minimalLevi F G T i nu T₀ j z m.val).symm.eq
    change π ((lifts.lift B₀ u * a')⁻¹ * x) ∈ B
    refine ⟨_, ⟨m, hm, rfl⟩, π k, hk, ?_⟩
    rw [← heq, map_mul, map_inv, map_mul, (lifts.isLift B₀).lift, map_mul, map_mul, ← hp]
    change _ = (u.val * π a')⁻¹ * (u.val * map F D.levi G D.leviInclusion m.val * π a' * π k)
    rw [mul_assoc u.val _ (π a'), hc, ← mul_assoc u.val, mul_assoc (u.val * π a'), inv_mul_cancel_left]

end Langlands.Covering.CentralCover
