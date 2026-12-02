import Langlands.Geometry.Building.TameDescent.GaloisAction
import Langlands.Geometry.Building.BuildingChamberIncidence
import Langlands.Geometry.Building.AffineChamberTransitivity
import Langlands.Geometry.Building.BuildingFacetPartition
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.Geometry.Building.ValuationBuildingRealizationTransport

/-!
# Rigidity of the building: equivariant isomorphisms are the identity

This module proves `EquivariantBuildingAutomorphismStatement`: in a valid KP building assignment,
every isomorphism of buildings `Φ : B(G) → B(G)` with `Φ(g · y) = g · Φ(y)` for `g ∈ G(F)` is
the identity (KP Corollary 4.2.21, extended from isometries to isomorphisms of buildings).

* `AffineRootSystem.apply_eq_self_of_forall_facetRel`: an affine map of the apartment that maps
  every point into its own facet is the identity (uses AR 1 and the corrected AR 4).
* `ParahoricBuildingData.image_eq_self_of_isEquivariantBuildingIso`: under Axiom 4.1.9 an
  equivariant isomorphism maps every facet onto itself, because a facet and its image have the
  same stabilizer in `G(F)^0` and distinct facets have distinct stabilizers.
* `ParahoricBuildingData.apply_apartmentMap_eq_of_isEquivariantBuildingIso`: it fixes the
  image of `A(S)` pointwise (uses that the stabilizer of `A(S)` is `N(F)`, Axiom 4.1.1).
* `equivariantBuildingAutomorphism`: the statement, by equivariance and `B(G) = G(F) · A(S)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

/-! ### Affine maps preserving every facet of an affine root system -/

namespace AffineRootSystem

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]

/-- An affine functional `d` vanishing on two distinct level sets `{ψ = 0}` and `{ψ = r}` of a
non-constant affine functional `ψ` vanishes identically. -/
theorem eq_zero_of_eq_zero_on_levels {ψ d : A →ᵃ[ℝ] ℝ} (hψ : ψ.linear ≠ 0) {r : ℝ} (hr : r ≠ 0)
    (h0 : ∀ x, ψ x = 0 → d x = 0) (hr' : ∀ x, ψ x = r → d x = 0) (x : A) : d x = 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_apply_eq_zero hψ
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, ψ.linear v₀ ≠ 0 := by
    by_contra! h
    exact hψ (LinearMap.ext h)
  set v₁ : V := (ψ.linear v₀)⁻¹ • v₀ with hv₁def
  have hv₁ : ψ.linear v₁ = 1 := by
    rw [hv₁def, map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]
  have hψvadd : ∀ (v : V) (p : A), ψ (v +ᵥ p) = ψ.linear v + ψ p := fun v p => by
    rw [AffineMap.map_vadd, vadd_eq_add]
  have hdvadd : ∀ (v : V) (p : A), d (v +ᵥ p) = d.linear v + d p := fun v p => by
    rw [AffineMap.map_vadd, vadd_eq_add]
  set t : ℝ := ψ x with ht
  set w : V := x -ᵥ x₀ with hw
  have hψw : ψ.linear w = t := by
    rw [hw, AffineMap.linear_apply_vsub, hx₀, vsub_eq_sub, sub_zero]
  -- the point `p` with `ψ p = 0` and the point `q = r • v₁ +ᵥ p` with `ψ q = r`
  set p : A := (w - t • v₁) +ᵥ x₀ with hp
  have hψp : ψ p = 0 := by
    rw [hp, hψvadd, hx₀, map_sub, map_smul, hv₁, hψw, smul_eq_mul, mul_one, sub_self, add_zero]
  have hdp : d p = 0 := h0 p hψp
  have hψq : ψ (r • v₁ +ᵥ p) = r := by
    rw [hψvadd, hψp, map_smul, hv₁, smul_eq_mul, mul_one, add_zero]
  have hdq : d (r • v₁ +ᵥ p) = 0 := hr' _ hψq
  have hdv₁ : d.linear v₁ = 0 := by
    rw [hdvadd, hdp, add_zero, map_smul, smul_eq_mul] at hdq
    exact (mul_eq_zero.1 hdq).resolve_left hr
  have hx : x = t • v₁ +ᵥ p := by
    rw [hp, vadd_vadd, show t • v₁ + (w - t • v₁) = w by abel, hw, vsub_vadd]
  rw [hx, hdvadd, hdp, map_smul, hdv₁, smul_zero, add_zero]

/-- **An affine map preserving every facet is the identity.** Let `Ψ` be an affine root system
(of any rank) on the real affine space `A`. If an affine map `h : A → A` maps every point `x`
into the facet of `x` (`facetRel Ψ x (h x)`), then `h x = x` for every `x`. -/
theorem apply_eq_self_of_forall_facetRel {Ψ : Set (A →ᵃ[ℝ] ℝ)}
    (hΨ : IsAffineRootSystemWithRankZero Ψ) {h : A →ᵃ[ℝ] A}
    (hh : ∀ x, facetRel Ψ x (h x)) (x : A) : h x = x := by
  -- every affine root is invariant under `h`
  have hinv : ∀ ψ ∈ Ψ, ∀ y, ψ (h y) = ψ y := by
    intro ψ hψ
    obtain ⟨ψ₂, ⟨hψ₂, hψ₂lin⟩, hψ₂ne⟩ :=
      (hΨ.infinite_fiber ψ hψ).exists_notMem_finite (Set.finite_singleton ψ)
    rw [Set.mem_singleton_iff] at hψ₂ne
    have hconst : ∀ y z : A, ψ₂ y - ψ y = ψ₂ z - ψ z := fun y z =>
      apply_eq_apply_of_linear_eq_zero (f := ψ₂ - ψ)
        (by rw [AffineMap.sub_linear, hψ₂lin, sub_self]) y z
    obtain ⟨y₀⟩ : Nonempty A := inferInstance
    set s : ℝ := ψ₂ y₀ - ψ y₀ with hs
    have hψ₂eq : ∀ y, ψ₂ y = ψ y + s := fun y => by
      rw [hs, ← hconst y y₀]; ring
    have hs0 : s ≠ 0 := by
      intro h0
      exact hψ₂ne (AffineMap.ext fun y => by rw [hψ₂eq, h0, add_zero])
    have hsign : ∀ (χ : A →ᵃ[ℝ] ℝ), χ ∈ Ψ → ∀ y, χ y = 0 → χ (h y) = 0 := by
      intro χ hχ y hy
      have := hh y χ hχ
      rw [hy, sign_zero, eq_comm, sign_eq_zero_iff] at this
      exact this
    intro y
    have key := eq_zero_of_eq_zero_on_levels (d := ψ.comp h - ψ) (hΨ.linear_ne_zero ψ hψ)
      (r := -s) (neg_ne_zero.2 hs0)
      (fun z hz => by
        rw [AffineMap.coe_sub, Pi.sub_apply, AffineMap.comp_apply, hsign ψ hψ z hz, hz, sub_self])
      (fun z hz => by
        have hψ₂z : ψ₂ z = 0 := by rw [hψ₂eq, hz, neg_add_cancel]
        have hψ₂hz := hsign ψ₂ hψ₂ z hψ₂z
        rw [hψ₂eq] at hψ₂hz
        rw [AffineMap.coe_sub, Pi.sub_apply, AffineMap.comp_apply, hz]
        linarith) y
    rw [AffineMap.coe_sub, Pi.sub_apply, AffineMap.comp_apply, sub_eq_zero] at key
    exact key
  -- the roots separate the points of `A`
  have hall : ∀ φ : Module.Dual ℝ V, φ (h x -ᵥ x) = 0 := by
    intro φ
    have hmem : φ ∈ Submodule.span ℝ (derivativeRoots Ψ) := by
      rw [hΨ.span_derivativeRoots_eq_top]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun φ _ => φ (h x -ᵥ x) = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨ψ, hψ, rfl⟩
      rw [AffineMap.linear_apply_vsub, hinv ψ hψ x, vsub_self]
    · rfl
    · intro φ₁ φ₂ _ _ h₁ h₂
      rw [LinearMap.add_apply, h₁, h₂, add_zero]
    · intro c φ₁ _ h₁
      rw [LinearMap.smul_apply, h₁, smul_zero]
  exact vsub_eq_zero_iff_eq.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 hall)

end AffineRootSystem

/-! ### Equivariant isomorphisms of buildings -/

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G}

/-- **Equivariant isomorphisms fix every facet.** Under KP Axiom 4.1.9 (`HasTitsSystem`), a
`G(F)`-equivariant isomorphism of buildings `Φ : B(G) → B(G)` maps every facet `Y` onto itself:
`Y` and `Φ(Y)` have the same stabilizer in `G(F)^0`, and distinct facets have distinct
stabilizers. -/
theorem image_eq_self_of_isEquivariantBuildingIso (hT : P.HasTitsSystem)
    (hD : P.SatisfiesApartmentAxioms) {Φ : P.ReducedBuilding ≃ P.ReducedBuilding}
    (hΦ : ValuationBuildingData.IsEquivariantBuildingIso P.toValuationBuildingData
      P.toValuationBuildingData (MonoidHom.id _) Φ)
    {Y : Set P.ReducedBuilding} (hY : P.IsFacet Y) : Φ '' Y = Y := by
  obtain ⟨x⟩ : Nonempty P.Apartment := inferInstance
  obtain ⟨Ca, hCa, -⟩ := (AffineRootSystem.isFacet_facet P.affineRoots x).exists_isChamber_isFaceOf
    hD.isAffineRootSystem_affineRoots.isLocallyFiniteReflectionArrangement
  obtain ⟨W, _, π, Sgen, hTS⟩ := hT Ca hCa
  have hcomm := ValuationBuildingData.image_smul_of_equivariantEquiv P.toValuationBuildingData
    P.toValuationBuildingData Φ (fun g y => hΦ.2 g y)
  let Fc : BuildingFacet P.toValuationBuildingData := ⟨Y, hY⟩
  let Fc' : BuildingFacet P.toValuationBuildingData := ⟨Φ '' Y, (hΦ.1.isFacet_image_iff Y).2 hY⟩
  have hstab : P.facetZeroStabilizer Fc' = P.facetZeroStabilizer Fc := by
    ext g
    change g ∈ P.zeroStabilizerIn (Φ '' Y) ↔ g ∈ P.zeroStabilizerIn Y
    rw [mem_zeroStabilizerIn, mem_zeroStabilizerIn]
    rw [← hcomm]
    exact (Set.image_injective.2 Φ.injective).eq_iff
  exact congrArg Subtype.val
    (hTS.bijOn_facetZeroStabilizer.injOn (Set.mem_univ Fc') (Set.mem_univ Fc) hstab)

/-- **Equivariant isomorphisms fix the standard apartment pointwise.** Under KP Axiom 4.1.9 and
the identification of the stabilizer of `A(S)` with `N(F)`, a `G(F)`-equivariant isomorphism of
buildings fixes every point of the image of `A(S)`. -/
theorem apply_apartmentMap_eq_of_isEquivariantBuildingIso (hT : P.HasTitsSystem)
    (hD : P.SatisfiesApartmentAxioms)
    (hN : P.toValuationBuildingData.HasNormalizerApartmentStabilizer)
    {Φ : P.ReducedBuilding ≃ P.ReducedBuilding}
    (hΦ : ValuationBuildingData.IsEquivariantBuildingIso P.toValuationBuildingData
      P.toValuationBuildingData (MonoidHom.id _) Φ) (x : P.Apartment) :
    Φ (P.apartmentMap x) = P.apartmentMap x := by
  have hfac : ∀ Y, P.IsFacet Y → Φ '' Y = Y := fun Y hY =>
    image_eq_self_of_isEquivariantBuildingIso hT hD hΦ hY
  have hYx : ∀ x, (P.buildingFacetAt (P.apartmentMap x) : Set P.ReducedBuilding) =
      P.translatedApartmentMap 1 '' AffineRootSystem.facet P.affineRoots x := fun x => by
    rw [← P.buildingFacetAt_translatedApartmentMap hD 1 x,
      ValuationBuildingData.translatedApartmentMap_one]
  -- `Φ` maps each point of `A(S)` into its own facet
  have hmem : ∀ x, ∃ x' ∈ AffineRootSystem.facet P.affineRoots x,
      P.apartmentMap x' = Φ (P.apartmentMap x) := by
    intro x
    have h1 : Φ (P.apartmentMap x) ∈
        Φ '' (P.buildingFacetAt (P.apartmentMap x) : Set P.ReducedBuilding) :=
      Set.mem_image_of_mem _ (P.mem_buildingFacetAt _)
    rw [hfac _ (P.buildingFacetAt _).property, hYx] at h1
    obtain ⟨x', hx', hx'eq⟩ := h1
    rw [ValuationBuildingData.translatedApartmentMap_one] at hx'eq
    exact ⟨x', hx', hx'eq⟩
  -- `Φ` maps the image of `A(S)` onto itself
  have hA : Φ '' P.apartmentImage = P.apartmentImage := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨x', -, hx'⟩ := hmem x
      exact ⟨x', hx'⟩
    · rintro _ ⟨x, rfl⟩
      have h1 : P.apartmentMap x ∈
          Φ '' (P.buildingFacetAt (P.apartmentMap x) : Set P.ReducedBuilding) := by
        rw [hfac _ (P.buildingFacetAt _).property]
        exact P.mem_buildingFacetAt _
      obtain ⟨y, hy, hyeq⟩ := h1
      refine ⟨y, ?_, hyeq⟩
      rw [hYx] at hy
      obtain ⟨z, -, rfl⟩ := hy
      exact ⟨z, (ValuationBuildingData.translatedApartmentMap_one _ z).symm⟩
  -- the chart of `Φ` on `A(S)` is a translation by an element of `N(F)`
  obtain ⟨g₂, f, hf⟩ := hΦ.1.exists_affineEquiv 1
  have hf' : ∀ x, Φ (P.apartmentMap x) = g₂ • P.apartmentMap (f x) := fun x => by
    have := hf x
    rw [ValuationBuildingData.translatedApartmentMap_one] at this
    exact this
  have hrange : Φ '' P.apartmentImage = g₂ • P.apartmentImage := by
    ext y
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨P.apartmentMap (f x), ⟨f x, rfl⟩, (hf' x).symm⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨P.apartmentMap (f.symm z), ⟨_, rfl⟩, ?_⟩
      rw [hf', AffineEquiv.apply_symm_apply]
  have hg₂ : g₂ ∈ normalizerPoints P.i := by
    rw [← hN, MulAction.mem_stabilizer_iff, ← hrange, hA]
  let n : normalizerPoints P.i := ⟨g₂, hg₂⟩
  let h : P.Apartment ≃ᵃ[ℝ] P.Apartment := f.trans (P.apartment.normalizerAffineEquiv n)
  have hΦa : ∀ x, Φ (P.apartmentMap x) = P.apartmentMap (h x) := fun x => by
    rw [hf']
    exact P.normalizer_smul_apartmentMap n (f x)
  -- the affine map `h` preserves every facet of `A(S)`, hence is the identity
  have hrel : ∀ x, AffineRootSystem.facetRel P.affineRoots x (h.toAffineMap x) := by
    intro x
    obtain ⟨x', hx', hx'eq⟩ := hmem x
    rw [hΦa] at hx'eq
    have hinj := P.apartment.apartmentMap_injective P.isConnectedReductive P.isMaximalSplitTorus
    rw [AffineEquiv.coe_toAffineMap, ← hinj hx'eq]
    exact AffineRootSystem.mem_facet.1 hx'
  rw [hΦa]
  congr 1
  exact AffineRootSystem.apply_eq_self_of_forall_facetRel hD.isAffineRootSystem_affineRoots hrel x

end ParahoricBuildingData

/-- **Rigidity of the building (KP Corollary 4.2.21 for isomorphisms of buildings).** In a valid
KP building assignment, every `G(F)`-equivariant isomorphism of buildings `B(G) → B(G)` is the
identity. -/
theorem equivariantBuildingAutomorphism : EquivariantBuildingAutomorphismStatement.{u} := by
  intro 𝔅 h𝔅 F _ _ _ _ G _ hG Φ hΦ
  have hav := h𝔅 F G hG
  have hT := hav.titsSystem
  have hD := hav.affineRootSystem.apartmentAxioms
  have hN := hav.existenceOfBuilding.building.normalizerApartmentStabilizer
  ext y
  obtain ⟨g, x, rfl⟩ := (𝔅.buildingData F G hG).exists_smul_apartmentMap y
  rw [Equiv.refl_apply, hΦ.2, MonoidHom.id_apply,
    ParahoricBuildingData.apply_apartmentMap_eq_of_isEquivariantBuildingIso hT hD hN hΦ x]

end Langlands.Geometry.Building
