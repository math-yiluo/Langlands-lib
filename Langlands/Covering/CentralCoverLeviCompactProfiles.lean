import Langlands.Automorphic.GroupSchemeHarishChandraLeviCompact
import Langlands.Covering.CentralCoverCompactProfiles
import Langlands.Covering.CentralCoverPullbackRestriction
import Langlands.Covering.CentralCoverUnipotentConjugation

/-! # Compact profiles of translated covering Levi restrictions -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory NumberField Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine U.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {p : P ⟶ G} (iU : U ⟶ P) (l : M ⟶ P)
  (jU : parabolicUnipotentImage F p iU →* E)
  (hjU : ∀ u, π (jU u) = u.val)

local notation "A" => AdelicGroupPoints F G
local notation "R" => parabolicUnipotentImage F p iU
local notation "q" => (l ≫ p)
local notation "j" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F M G q)
local notation "E₁" => CoverPullback π j
local notation "a" => coverPullbackToAmbient π j
local notation "pM" => coverPullbackProjection π j

omit [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine U.X.left]
  [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem levi_conj_mem_radical (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (m : AdelicGroupPoints F M) {x : A} (hx : x ∈ R) :
    j m * x * (j m)⁻¹ ∈ R := by
  obtain ⟨u, rfl⟩ := hx
  let m₀ := AdelicGroupPoints.map F M P l m
  let u₀ := AdelicGroupPoints.map F U P iU u
  have hr : m₀ * u₀ * m₀⁻¹ ∈ (SubgroupFunctor.range iU).carrier
      ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (Adeles F)))) :=
    hU.1.isNormal _ m₀ u₀ (Subgroup.mem_top _) ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := hr
  change AdelicGroupPoints.map F U P iU v = m₀ * u₀ * m₀⁻¹ at hv
  have h := congrArg (AdelicGroupPoints.map F P G p) hv
  rw [map_mul, map_mul, map_inv] at h
  refine ⟨v, ?_⟩
  change AdelicGroupPoints.map F U G (iU ≫ p) v =
    AdelicGroupPoints.map F M G q m * AdelicGroupPoints.map F U G (iU ≫ p) u *
      (AdelicGroupPoints.map F M G q m)⁻¹
  rw [map_comp_apply_of_hom (p := p) iU v, map_comp_apply_of_hom (p := p) l m,
    map_comp_apply_of_hom (p := p) iU u]
  exact h

omit [IsAffine G.X.left] [IsAffine M.X.left] [IsTopologicalGroup E] in
include hπ hjU in
private theorem coverLevi_conj_mem_radical (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (m : E₁) (u : R) : a m * jU u * (a m)⁻¹ ∈ jU.range := by
  let : Smooth U.X.hom := hU.1.smooth
  have hc (z : R) : (MulAut.conj (π (a m))) z.val ∈ R := by
    change π (a m) * z.val * (π (a m))⁻¹ ∈ R
    rw [coverPullback_commutes]
    exact levi_conj_mem_radical iU l hU (pM m) z.property
  exact ⟨⟨_, hc u⟩, (coverUnipotentConjugation F G U (iU ≫ p) hU.1.isUnipotent inferInstance
    E π hπ R jU jU hjU hjU (a m) hc u).symm⟩

/-- Fixed finite-dimensional ambient compact profiles give fixed finite-dimensional Levi
profiles at each translate lying over the ambient maximal compact. -/
def CoverLeviCompactProfilesStatement : Prop :=
  have := ‹IsAffine U.X.left›;
  have := ‹IsTopologicalGroup E›
  have := hπ
  have := hjU
  IsConnectedReductive G → IsParabolicSubgroup p →
    LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l →
    IsIso (subgroupMultiplication l iU) →
  ∀ (K : Subgroup A), IsMaximalCompactSubgroup F G K →
    ∃ H : Subgroup (InfiniteAdelicGroupPoints F M), CompactIwasawa.IsMaximalCompact H ∧
      ∀ (t : E), π t ∈ K →
      ∀ (W : Submodule ℂ (infiniteSubgroupPreimage π (K.comap (ofInfinite F G).toMonoidHom) → ℂ)),
        FiniteDimensional ℂ W →
      ∃ V : Submodule ℂ (infiniteSubgroupPreimage pM H → ℂ), FiniteDimensional ℂ V ∧
        ∀ f : E → ℂ, IsLeftInvariantUnder jU.range f →
          HasCoverCompactProfiles (K.comap (ofInfinite F G).toMonoidHom) W f →
          HasCoverCompactProfiles H V (coverPullbackRestriction (π := π) q t f)

set_option maxHeartbeats 850000 in
theorem coverLeviCompactProfiles : CoverLeviCompactProfilesStatement hπ iU l jU hjU := by
  intro hG hp hU hLevi hmul K hK
  let : IsIso (subgroupMultiplication l iU) := hmul
  let : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
  let : IsAffine P.X.left := isAffine_of_isAffineHom p.hom.hom.left
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  obtain ⟨H, hH, v, hv⟩ := exists_leviCompact_conj_by_radical p iU l hG hp hLevi Kinf
    hK.isMaximalCompact_comap_ofInfinite
  let u : R := ⟨AdelicGroupPoints.map F U G (iU ≫ p) (ofInfinite F U v), ⟨_, rfl⟩⟩
  let b := jU u
  let uInf := U.affinePointsTarget (iU ≫ p) (CommAlgCat.of F (InfiniteAdeleRing F)) v
  have hb : π b = ofInfinite F G uInf := (hjU u).trans (map_ofInfinite (iU ≫ p) v)
  refine ⟨H, hH, fun t ht W hW => ?_⟩
  let K₁ := infiniteSubgroupPreimage pM H
  let K₂ := infiniteSubgroupPreimage π Kinf
  let c (k : K₁) := b * a k.val * b⁻¹
  have hc (k : K₁) : π (c k) ∈ K ∧ finite F G (π (c k)) = 1 := by
    obtain ⟨z, hz, he⟩ := k.property
    change ofInfinite F M z = pM k.val at he
    have hproj : π (c k) = ofInfinite F G
        (uInf * M.affinePointsTarget q (CommAlgCat.of F (InfiniteAdeleRing F)) z * uInf⁻¹) := by
      simp only [c, map_mul, map_inv, hb, coverPullback_commutes]
      change ofInfinite F G uInf * AdelicGroupPoints.map F M G q (pM k.val) *
        (ofInfinite F G uInf)⁻¹ = _
      rw [← he, map_ofInfinite]
    refine ⟨?_, by rw [hproj, finite_ofInfinite]⟩
    rw [hproj]
    exact hv z hz
  have hPull (k : K₁) : t⁻¹ * c k * t ∈ K₂ := by
    let s := t⁻¹ * c k * t
    have hsK : π s ∈ K := by
      simp only [s, map_mul, map_inv]
      exact K.mul_mem (K.mul_mem (K.inv_mem ht) (hc k).1) ht
    have hsF : finite F G (π s) = 1 := by
      simp only [s, map_mul, map_inv, (hc k).2, mul_one, inv_mul_cancel]
    have hs : ofInfinite F G (infinite F G (π s)) = π s := by
      rw [ofInfinite_eq_pair, ← hsF, pair_projections]
    have hsH : infinite F G (π s) ∈ Kinf := by
      change ofInfinite F G (infinite F G (π s)) ∈ K
      rwa [hs]
    exact ⟨_, hsH, hs⟩
  let pull (k : K₁) : K₂ := ⟨t⁻¹ * c k * t, hPull k⟩
  let D : (K₂ → ℂ) →ₗ[ℂ] (K₁ → ℂ) := LinearMap.funLeft ℂ ℂ pull
  let : FiniteDimensional ℂ W := hW
  refine ⟨W.map D, Module.Finite.map _ _, fun f hLeft hProfile x => ?_⟩
  refine ⟨_, hProfile (a x * t), funext fun k => ?_⟩
  change f ((a x * t) * (t⁻¹ * c k * t)) = f (a (x * k.val) * t)
  let y := a x * c k
  let z := a (x * k.val)
  have hprod : y * z⁻¹ = (a x * b * (a x)⁻¹) * (z * b⁻¹ * z⁻¹) := by
    simp only [y, z, c, map_mul]
    group
  have hyz : y * z⁻¹ ∈ jU.range := by
    rw [hprod]
    exact jU.range.mul_mem
      (coverLevi_conj_mem_radical hπ iU l jU hjU hU x u)
      (by simpa only [map_inv] using
        coverLevi_conj_mem_radical hπ iU l jU hjU hU (x * k.val) u⁻¹)
  rw [show (a x * t) * (t⁻¹ * c k * t) = (y * z⁻¹) * (z * t) by dsimp [y]; group]
  exact hLeft _ hyz _

end Langlands.Covering.CentralCover
