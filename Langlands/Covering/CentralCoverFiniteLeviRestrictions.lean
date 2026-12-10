import Langlands.Automorphic.GroupSchemeHarishChandraLeviRestriction
import Langlands.Covering.CentralCoverCompactProfiles
import Langlands.Covering.CentralCoverPullbackRestriction
import Langlands.Global.EisensteinEvaluationMatrix

/-! # Finite detection by translated Levi restrictions on a covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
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

omit [IsAffine G.X.left] [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem projected_parabolic_factorization [IsIso (subgroupMultiplication l iU)]
    {K : Subgroup A} (hK : IsIwasawaCompact p K) (x : A) :
    ∃ (u : AdelicGroupPoints F U) (m : AdelicGroupPoints F M) (k : K),
      AdelicGroupPoints.map F U G (iU ≫ p) u * (j m * k.val) = x := by
  obtain ⟨y, k, hk, rfl⟩ := hK.exists_eq x
  let : IsIso (subgroupMultiplication iU l) :=
    (isIso_subgroupMultiplication_reverse_iff l iU).mp inferInstance
  obtain ⟨u, m, hy⟩ := exists_factorization_of_isIso_subgroupMultiplication iU l y
  change AdelicGroupPoints.map F U P iU u * AdelicGroupPoints.map F M P l m = y at hy
  refine ⟨u, m, ⟨k, hk⟩, ?_⟩
  change AdelicGroupPoints.map F U G (iU ≫ p) u *
    (AdelicGroupPoints.map F M G q m * k) = AdelicGroupPoints.map F P G p y * k
  rw [← hy, map_mul, ← mul_assoc, map_comp_apply_of_hom, map_comp_apply_of_hom]

/-- A fixed finite level and finite-dimensional infinite compact profiles allow
finitely many right translates of the covering Levi to detect the function. -/
def CoverFiniteLeviRestrictionsStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hπ
  have := hjU
  IsIso (subgroupMultiplication l iU) →
  ∀ (K : Subgroup A), IsMaximalCompactSubgroup F G K → IsIwasawaCompact p K →
  ∀ (L : Subgroup E), IsFiniteLevelSubgroup π L →
  ∀ (W : Submodule ℂ (infiniteSubgroupPreimage π (K.comap (ofInfinite F G).toMonoidHom) → ℂ)),
    FiniteDimensional ℂ W →
    ∃ T : Finset E, (∀ t ∈ T, π t ∈ K) ∧
      ∀ f : E → ℂ, IsLeftInvariantUnder jU.range f → IsRightInvariantUnder L f →
      HasCoverCompactProfiles (K.comap (ofInfinite F G).toMonoidHom) W f →
      (∀ t ∈ T, coverPullbackRestriction (π := π) q t f = 0) → f = 0

set_option maxHeartbeats 1000000 in
theorem coverFiniteLeviRestrictions : CoverFiniteLeviRestrictionsStatement hπ iU l jU hjU := by
  classical
  intro hmul K hKmax hK L hL W hW
  let : IsIso (subgroupMultiplication l iU) := hmul
  let : FiniteDimensional ℂ W := hW
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let Kfin := K.comap (ofFinite F G).toMonoidHom
  let K₁ := infiniteSubgroupPreimage π Kinf
  let K₂ := (Kfin.map (ofFinite F G).toMonoidHom).comap π
  have hK₁ (x : K₁) : π x.val ∈ K := by
    obtain ⟨z, hz, he⟩ := x.property
    change ofInfinite F G z ∈ K at hz
    exact he ▸ hz
  have hK₂ (x : K₂) : π x.val ∈ K := by
    obtain ⟨z, hz, he⟩ := x.property
    change ofFinite F G z ∈ K at hz
    exact he ▸ hz
  have hK₂c : IsCompact (K₂ : Set E) :=
    hπ.isProperMap.isCompact_preimage
      (hKmax.isMaximalCompact_comap_ofFinite.1.image (ofFinite F G).continuous)
  let : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂c
  let L₂ : Subgroup K₂ := L.comap K₂.subtype
  have hL₂ : IsOpen (L₂ : Set K₂) := by
    apply L₂.isOpen_of_mem_nhds (g := 1)
    obtain ⟨V, hV, hmem⟩ := hL.2
    have hcont : Tendsto (Subtype.val : K₂ → E) (𝓝 1) (𝓝 1) :=
      continuous_subtype_val.tendsto' 1 1 rfl
    refine mem_of_superset (hcont hV) fun y hy => hmem _ hy ?_
    obtain ⟨z, _, he⟩ := y.property
    change ofFinite F G z = π y.val at he
    change infinite F G (π y.val) = 1
    rw [← he, infinite_ofFinite]
  let O : OpenSubgroup K₂ := ⟨L₂, hL₂⟩
  obtain ⟨B, hB⟩ := exists_finset_mem_leftCoset O (isCompact_univ (X := K₂))
  obtain ⟨k, ev, hev⟩ := EisensteinJet.exists_evaluationEquiv W.subtype W.injective_subtype
  let T := (B.product (Finset.univ : Finset (Fin (Module.finrank ℂ W)))).image
    (fun s => s.1.val * (k s.2).val)
  refine ⟨T, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨b, i⟩, _, rfl⟩ := Finset.mem_image.mp ht
    rw [map_mul]
    exact K.mul_mem (hK₂ b) (hK₁ (k i))
  intro f hLeft hRight hProfile hVan
  funext x
  obtain ⟨u, m, k₀, hx⟩ := projected_parabolic_factorization iU l hK (π x)
  obtain ⟨m₁, hm₁⟩ := (coverPullback (π := π) q hπ).surjective m
  let u₀ : R := ⟨AdelicGroupPoints.map F U G (iU ≫ p) u, ⟨u, rfl⟩⟩
  let t := (jU u₀ * a m₁)⁻¹ * x
  have ht : π t = k₀.val := by
    simp only [t, map_mul, map_inv, hjU, coverPullback_commutes, hm₁]
    change (AdelicGroupPoints.map F U G (iU ≫ p) u * j m)⁻¹ * π x = _
    rw [← hx, ← mul_assoc (AdelicGroupPoints.map F U G (iU ≫ p) u) (j m) k₀.val,
      inv_mul_cancel_left]
  have hx' : x = jU u₀ * (a m₁ * t) := by
    rw [← mul_assoc, show (jU u₀ * a m₁) * t = x from mul_inv_cancel_left ..]
  change f x = 0
  rw [hx', hLeft (jU u₀) ⟨u₀, rfl⟩]
  obtain ⟨b₀, hb₀⟩ := hπ.surjective (ofFinite F G (finite F G k₀.val))
  let b₁ : K₂ := ⟨b₀, ⟨_, ((hKmax.mem_iff k₀.val).mp k₀.property).2, hb₀.symm⟩⟩
  obtain ⟨b, hb, hlevel⟩ := hB b₁ (Set.mem_univ _)
  let e : K₂ := b⁻¹ * b₁
  have heL : e.val ∈ L := hlevel
  let t₁ := b₀⁻¹ * t
  have ht₁ : π t₁ = ofInfinite F G (infinite F G k₀.val) := by
    let b' := ofFinite F G (finite F G k₀.val)
    let s' := ofInfinite F G (infinite F G k₀.val)
    have hprod : b' * s' = k₀.val := by
      dsimp only [b', s']
      rw [ofFinite_eq_pair, ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, one_mul, mul_one,
        pair_projections]
    rw [map_mul, map_inv, hb₀, ht]
    change b'⁻¹ * k₀.val = s'
    exact (congrArg (b'⁻¹ * ·) hprod.symm).trans (inv_mul_cancel_left _ _)
  let s := e.val * t₁ * e.val⁻¹
  have hsπ : π s = ofInfinite F G (infinite F G k₀.val) := by
    obtain ⟨y, _, hy⟩ := e.property
    change ofFinite F G y = π e.val at hy
    simp only [s, map_mul, map_inv, ht₁, ← hy]
    rw [← (factors_commute F G (infinite F G k₀.val) y).eq, mul_inv_cancel_right]
  let s₀ : K₁ := ⟨s, ⟨_, ((hKmax.mem_iff k₀.val).mp k₀.property).1, hsπ.symm⟩⟩
  have hb₁ : b.val * e.val = b₀ := mul_inv_cancel_left b.val b₀
  have ht' : a m₁ * t = (a m₁ * b.val * s) * e.val := by
    calc
      _ = a m₁ * (b₀ * t₁) := by rw [show b₀ * t₁ = t from mul_inv_cancel_left ..]
      _ = (a m₁ * b.val * s) * e.val := by rw [← hb₁]; dsimp [s]; group
  rw [ht', hRight e.val heL]
  let profile : W := ⟨fun z : K₁ => f ((a m₁ * b.val) * z.val), hProfile (a m₁ * b.val)⟩
  have hp0 : ev profile = 0 := by
    funext i
    rw [hev]
    have hi : b.val * (k i).val ∈ T :=
      Finset.mem_image.mpr ⟨(b, i), Finset.mem_product.mpr ⟨hb, Finset.mem_univ i⟩, rfl⟩
    have hv := congrFun (hVan (b.val * (k i).val) hi) m₁
    change f (a m₁ * (b.val * (k i).val)) = 0 at hv
    simpa only [profile, Submodule.subtype_apply, ← mul_assoc, Pi.zero_apply] using hv
  have hpz : profile = 0 := ev.injective (hp0.trans (map_zero ev).symm)
  exact congrArg (fun z : W => z.val s₀) hpz

end Langlands.Covering.CentralCover
