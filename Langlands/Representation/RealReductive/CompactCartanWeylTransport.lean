import Langlands.Representation.RealReductive.CompactCartanWeylDifference
import Langlands.Representation.RealReductive.CartanIdentityComponentRoots

/-! # Compact Weyl differences through the identity component -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "V" => (𝔱 →ₗ[ℝ] ℂ)
local notation "C" => R.compactPositiveRoots Δ
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "N" => weylNormalizer H (R.compactCartanSubgroup 𝔱)
local notation "S" => R.identityComponent
local notation "t" => R.identityComponentCartanSubalgebra 𝔱
local notation "E" => R.identityComponentCartanEquiv 𝔱
local notation "F" => R.identityComponentCartanFormEquiv 𝔱
local notation "N₀" => weylNormalizer (Subgroup.connectedComponentOfOne H)
  (R.identityComponent.compactCartanSubgroup (R.identityComponentCartanSubalgebra 𝔱))

private theorem compactPositiveRoots_transport (Δ : Set V) :
    (S).compactPositiveRoots (F '' Δ) = F '' R.compactPositiveRoots Δ := by
  ext β
  obtain ⟨α, rfl⟩ := (F).surjective β
  simp [compactPositiveRoots, Set.mem_image, (F).injective.eq_iff,
    R.isCompactRoot_identityComponentCartanFormEquiv_iff]

private theorem compactRho_transport (h𝔱 : R.IsCompactCartan 𝔱) (Δ : Set V) :
    rho ((S).compactPositiveRoots (F '' Δ)) = F (rho (R.compactPositiveRoots Δ)) := by
  rw [R.compactPositiveRoots_transport]
  exact R.rho_identityComponentCartanFormEquiv
    ((compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset (fun _ hα => hα.2.1))

/-- The compact lowest weight is dominant integral without a connectedness
assumption on the ambient group. -/
theorem isCompactCartanDominantIntegralWeight_via_identityComponent
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam : V}
    (hdom : R.IsDominant 𝔱 Δ lam) (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ))
    (hnd : R.IsNondegenerateParameter 𝔱 lam Δ) :
    R.IsCompactCartanDominantIntegralWeight 𝔱 Δ (R.compactCartanLowestKTypeWeight Δ lam) := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have ht := R.isCompactCartan_identityComponentCartanSubalgebra h𝔱
  have hfin : Δ.Finite := (compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset
    (fun _ h => IsPositiveSystem.isRoot R 𝔱 hΔ h)
  have hi : (S).IsAnalyticallyIntegral t (F lam - rho (F '' Δ)) := by
    rw [R.rho_identityComponentCartanFormEquiv hfin, ← map_sub]
    exact R.isAnalyticallyIntegral_identityComponentCartanSubalgebra hint
  have hw := (S).isCompactCartanDominantIntegralWeight_lowestKTypeWeight
    (S).isInnerType_of_connectedSpace ht (R.isPositiveSystem_identityComponentCartanFormEquiv hΔ)
    (R.isDominant_identityComponentCartanFormEquiv h𝔱.1 hdom) hi
    (R.isNondegenerateParameter_identityComponentCartanFormEquiv h𝔱.1 hnd)
  constructor
  · intro α hα
    have hb := hw.1 (F α) (by rw [R.compactPositiveRoots_transport]; exact ⟨α, hα, rfl⟩)
    rw [compactCartanLowestKTypeWeight, R.rho_identityComponentCartanFormEquiv hfin,
      R.compactRho_transport h𝔱, ← map_nsmul, ← map_add, ← map_sub,
      R.rootPairing_identityComponentCartanFormEquiv 𝔱 h𝔱.1] at hb
    exact hb
  · rw [compactCartanLowestKTypeWeight, show lam + rho Δ = lam - rho Δ + 2 • rho Δ by abel]
    exact (R.analyticallyIntegralForms 𝔱).sub_mem
      ((R.analyticallyIntegralForms 𝔱).add_mem hint (R.isAnalyticallyIntegral_two_rho h𝔱 hΔ))
      (R.isAnalyticallyIntegral_two_compactRho h𝔱 hΔ)

private theorem lift_normalizer (n : N) :
    ∃ m : N₀, ((m : H) : G) = n ∧
      ((QuotientGroup.mk m : (S).compactWeylGroup t) = 1 →
        (QuotientGroup.mk n : R.compactWeylGroup 𝔱) = 1) := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hid (g : H) : g ∈ Subgroup.connectedComponentOfOne H := by
    rw [show Subgroup.connectedComponentOfOne H = ⊤ from connectedComponentOfOne_eq_top]
    exact Subgroup.mem_top _
  have hb (g : H) : g ∈ (S).compactCartanSubgroup t ↔ (g : G) ∈ R.compactCartanSubgroup 𝔱 := by
    constructor
    · intro hg
      exact (R.identityComponentCompactCartanInclusion 𝔱 ⟨g, hg⟩).property
    · intro hg
      refine ⟨hid _, ?_⟩
      rintro _ ⟨X, hX, rfl⟩
      apply Subtype.ext
      have he := congrArg Subtype.val ((R.mem_compactCartanSubgroup.mp hg).2 X hX)
      rw [R.coe_adjoint_apply] at he
      exact he
  let g : H := ⟨n, n.property.1⟩
  have hg : g ∈ N₀ := by
    refine ⟨hid _, Subgroup.mem_normalizer_iff.mpr ?_⟩
    intro b
    rw [hb, hb]
    exact Subgroup.mem_normalizer_iff.mp n.property.2 b
  refine ⟨⟨g, hg⟩, rfl, ?_⟩
  rw [QuotientGroup.eq_one_iff, weylConjugation_ker, QuotientGroup.eq_one_iff, weylConjugation_ker]
  intro hk
  refine ⟨n.property.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro b h
  let b' : H := ⟨b, (R.mem_compactCartanSubgroup.mp h).1⟩
  exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hk.2 b' ((hb b').mpr h))

/-- Weyl differences are sums of compact positive roots, nonempty for a
nonidentity Weyl class, for the identity-component Weyl group of any ambient group. -/
theorem exists_compactWeylDifference (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {ν : V} (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν)
    (n : N) (hn : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱) :
    ∃ L : List V, (∀ α ∈ L, α ∈ C) ∧
      ν + rho C = R.weylAct 𝔱 n hn (ν + rho C) + L.sum ∧
      (L = [] → (QuotientGroup.mk n : R.compactWeylGroup 𝔱) = 1) := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨m, hm, hk⟩ := R.lift_normalizer n
  have ht := R.isCompactCartan_identityComponentCartanSubalgebra h𝔱
  have hν' : (S).IsCompactCartanDominantIntegralWeight t (F '' Δ) (F ν) := by
    refine ⟨?_, R.isAnalyticallyIntegral_identityComponentCartanSubalgebra hν.2⟩
    rw [R.compactPositiveRoots_transport]
    exact R.isDominant_identityComponentCartanFormEquiv h𝔱.1 hν.1
  let h := (S).conjSubalgebra_eq_of_compactCartanWeylNormalizer ht m
  have hact (μ : V) : (S).cartanConjForms h (F μ) = F (R.weylAct 𝔱 n hn μ) := by
    ext Y
    obtain ⟨X, rfl⟩ := (E).surjective Y
    change (S).cartanConjForms h (F μ) (E X) = F (R.weylAct 𝔱 n hn μ) (E X)
    rw [cartanConjForms_apply, identityComponentCartanFormEquiv_apply,
      identityComponentCartanFormEquiv_apply, LieEquiv.symm_apply_apply, R.weylAct_apply]
    apply congrArg μ
    apply (E).injective
    erw [LieEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [coe_cartanConjLieEquiv_symm]
    apply Subtype.ext
    rw [coe_adjoint_apply, identityComponent_toUnits, Subgroup.coe_inv, hm]
    rfl
  obtain ⟨L, hL, he, hem⟩ := (S).exists_compactWeylDifference_connected ht
    (R.isPositiveSystem_identityComponentCartanFormEquiv hΔ) hν' m
  rw [R.compactRho_transport h𝔱, ← map_add, hact] at he
  rw [R.compactPositiveRoots_transport] at hL
  refine ⟨L.map (F).symm, ?_, ?_, fun hnil => hk (hem (List.map_eq_nil_iff.mp hnil))⟩
  · intro α hα
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
    obtain ⟨γ, hγ, rfl⟩ := hL β hβ
    simpa only [LinearEquiv.symm_apply_apply] using hγ
  · simpa only [map_add, LinearEquiv.symm_apply_apply, map_list_sum] using
      congrArg (F).symm he

end Langlands.RealReductive.RealReductiveGroup
