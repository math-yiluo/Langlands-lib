import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.CartanRootTransport
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof
import Langlands.Representation.RealReductive.CompactCentreCartanFormulaExtensionStatement
import Langlands.Representation.RealReductive.CompactCentreDerivedCartanFormula
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof

/-! # Extending the compact Cartan character formula -/

noncomputable section

open Set
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.CompactCentreDerivedProduct.CartanData

attribute [local instance 100] LieRing.ofAssociativeRing

open private complexInclusion_injective from
  Langlands.Representation.RealReductive.CompactCentreDerivedCartanFormula

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {P : CompactCentreDerivedProduct R} (C : P.CartanData 𝔱)

local notation "D" => P.derivedGroup
local notation "B" => P.derivedGroup.compactCartanSubgroup C.cartan
local notation "B₀" => R.compactCartanSubgroup 𝔱
local notation "T" => centreIdentityComponent G
local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) B₀
local notation "Nᴰ" => weylNormalizer (Subgroup.connectedComponentOfOne (commutator G)) B

/-- In a compact central product, a Cartan normalizer element is the product of a
derived Cartan normalizer element and a central element, with the same Weyl class. -/
theorem exists_derivedNormalizer (n : N) :
    ∃ (d : Nᴰ) (z : T), (n : G) = ((d : commutator G) : G) * (z : G) ∧
      C.weylEquiv (QuotientGroup.mk d) = QuotientGroup.mk n := by
  let q := derivedCentreMultiplication G
  obtain ⟨⟨d, z⟩, h⟩ := P.finiteCentralCover.surjective (n : G)
  change q (d, z) = (n : G) at h
  have hdConn : d ∈ Subgroup.connectedComponentOfOne (commutator G) := by
    let := P.derived_connected
    change d ∈ connectedComponent (1 : commutator G)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  have hdNorm : d ∈ Subgroup.normalizer (B : Set (commutator G)) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro b
    rw [← C.mul_mem_compactCartanSubgroup_iff b 1,
      ← C.mul_mem_compactCartanSubgroup_iff (d * b * d⁻¹) 1]
    have hConj : q (d * b * d⁻¹, 1) = (n : G) * q (b, 1) * (n : G)⁻¹ := by
      rw [← h, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      exact Prod.ext rfl (by simp)
    change q (b, 1) ∈ B₀ ↔ q (d * b * d⁻¹, 1) ∈ B₀
    rw [hConj]
    exact (Subgroup.mem_normalizer_iff.mp n.property.2) _
  let nD : Nᴰ := ⟨d, hdConn, hdNorm⟩
  refine ⟨nD, z, h.symm, ?_⟩
  rw [C.weylEquiv_mk, QuotientGroup.eq, weylConjugation_ker]
  refine ⟨((N).mul_mem ((N).inv_mem (C.normalizerInclusion nD).property) n.property).1, ?_⟩
  change ((C.normalizerInclusion nD : G)⁻¹ * (n : G)) ∈ Subgroup.centralizer (B₀ : Set G)
  rw [C.normalizerInclusion_apply, ← h, derivedCentreMultiplication_apply, ← mul_assoc,
    inv_mul_cancel, one_mul]
  exact Subgroup.mem_centralizer_iff.mpr fun b _ =>
    Subgroup.mem_center_iff.mp (centreIdentityComponent_le_center z.property) b

/-- The central factor in a Cartan normalizer element acts trivially by adjoint action. -/
theorem adjoint_eq_of_derivedNormalizer (n : N) (d : Nᴰ) (z : T)
    (h : (n : G) = ((d : commutator G) : G) * (z : G)) :
    R.adjoint (n : G) = R.adjoint (C.normalizerInclusion d : G) := by
  rw [h, C.normalizerInclusion_apply, map_mul]
  have hz : R.adjoint (z : G) = 1 := by
    apply LinearEquiv.ext
    intro X
    exact R.adjoint_eq_self_of_mem_center (centreIdentityComponent_le_center z.property) X
  rw [hz, mul_one]

private theorem adjoint_inv_eq_of_derivedNormalizer (n : N) (d : Nᴰ) (z : T)
    (h : (n : G) = ((d : commutator G) : G) * (z : G)) :
    R.adjoint (n : G)⁻¹ = R.adjoint (C.normalizerInclusion d : G)⁻¹ := by
  simpa only [map_inv] using congrArg Inv.inv (C.adjoint_eq_of_derivedNormalizer n d z h)

/-- The Weyl action on a lifted form acts on the derived summand and fixes the
central summand. -/
theorem extendCartanForm_weylAct (d : Nᴰ)
    (hd : ∀ X ∈ C.cartan, (D).adjoint (d : commutator G)⁻¹ X ∈ C.cartan)
    (ν : C.cartan →ₗ[ℝ] ℂ) (η : 𝔷 →ₗ[ℝ] ℂ) :
    C.extendCartanForm ((D).weylAct C.cartan d hd ν) η =
      R.weylAct 𝔱 (C.normalizerInclusion d : G) (C.normalizer_preserves_cartan d).2
        (C.extendCartanForm ν η) := by
  let lam := C.extendCartanForm ν η
  let n : G := C.normalizerInclusion d
  let f := R.weylAct 𝔱 n (C.normalizer_preserves_cartan d).2 lam
  have hD : f.comp C.inclusion = (D).weylAct C.cartan d hd ν := by
    change (R.weylAct 𝔱 n (C.normalizer_preserves_cartan d).2 lam).comp C.inclusion = _
    rw [C.weylAct_restrict d hd, show lam.comp C.inclusion = ν from
      C.extendCartanForm_comp_inclusion ν η]
  ext X
  let Z := X - C.inclusion (C.projection X)
  have hZ : (Z : R.lieAlgebra) ∈ 𝔷 := C.sub_inclusion_projection_mem_center X
  have hCentral : f Z = η (C.centralProjection X) := by
    change lam ⟨R.adjoint n⁻¹ Z, _⟩ = _
    rw [show (⟨R.adjoint n⁻¹ Z, (C.normalizer_preserves_cartan d).2 Z Z.property⟩ : 𝔱) = Z from
      Subtype.ext (P.central_fixed n⁻¹ Z hZ)]
    have hZero := C.projection_eq_zero_of_mem_center Z hZ
    have hProjection : C.centralProjection Z = C.centralProjection X := by
      apply Subtype.ext
      change ((Z - C.inclusion (C.projection Z) : 𝔱) : R.lieAlgebra) = (Z : R.lieAlgebra)
      simp [hZero]
    simp [lam, extendCartanForm, hZero, hProjection]
  change (D).weylAct C.cartan d hd ν (C.projection X) + η (C.centralProjection X) = f X
  rw [← hD, LinearMap.comp_apply, ← hCentral, ← map_add]
  congr 1
  exact add_sub_cancel _ _

private theorem complexAdjoint_central {z : G} (hz : z ∈ Subgroup.center G)
    (Y : R.complexLieAlgebra) : R.complexAdjoint z Y = Y := by
  induction Y using TensorProduct.inductionOn with
  | tmul a X => rw [R.complexAdjoint_tmul, R.adjoint_eq_self_of_mem_center hz]
  | add X Y hX hY => rw [map_add, hX, hY]

private theorem exists_rootCharacter_of_derived {α : C.cartan →ₗ[ℝ] ℂ}
    (hα : (D).IsRoot C.cartan α) (ζ : B →* ℂˣ)
    (hζ : ∀ (b : B) (Y : (D).complexLieAlgebra), Y ∈ (D).rootSpace C.cartan (-α) →
      (D).complexAdjoint (b : commutator G) Y = (ζ b : ℂ) • Y) :
    ∃ ζ₀ : B₀ →* ℂˣ, (∀ (d : B) (z : T), ζ₀ (C.cartanCentreMultiplication (d, z)) = ζ d) ∧
      ∀ (b : B₀) (Y : R.complexLieAlgebra), Y ∈ R.rootSpace 𝔱 (-(α.comp C.projection)) →
        R.complexAdjoint (b : G) Y = (ζ₀ b : ℂ) • Y := by
  have hNeg := (compactCartanRootNegation D C.cartan C.cartan_compact α hα).2
  obtain ⟨Y, hY, hY₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeg.2
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hY₀
  have hVal : (fun d : B => (ζ d : ℂ)) =
      fun d : B => φ ((D).complexAdjoint (d : commutator G) Y) := by
    funext d
    rw [hζ d Y hY, map_smul, hφ, smul_eq_mul, mul_one]
  have hCont : Continuous ζ := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    change Continuous (fun d : B => (ζ d : ℂ))
    rw [hVal]
    exact ((D).continuous_apply_complexAdjoint φ Y).comp continuous_subtype_val
  have hAgree (d : B) (z : T) (hdz : ((d : commutator G) : G) = (z : G)) :
      ζ d = (1 : T →* ℂˣ) z := by
    apply Units.ext
    change (ζ d : ℂ) = 1
    have h := congrArg P.complexInclusion (hζ d Y hY)
    rw [← C.adjoint_inclusion, hdz, complexAdjoint_central (centreIdentityComponent_le_center z.property),
      map_smul] at h
    have hNonzero : P.complexInclusion Y ≠ 0 :=
      (complexInclusion_injective P).ne (by simpa only [map_zero] using hY₀)
    exact smul_left_injective ℂ hNonzero (h.symm.trans (one_smul ℂ _).symm)
  obtain ⟨ζ₀, _, hζ₀⟩ := C.exists_cartanCharacter_of_agreement ζ 1 hCont continuous_const hAgree
  have hLift (d : B) (z : T) : ζ₀ (C.cartanCentreMultiplication (d, z)) = ζ d := by
    simpa using hζ₀ d z
  refine ⟨ζ₀, hLift, ?_⟩
  intro b Y hY
  obtain ⟨⟨d, z⟩, rfl⟩ := C.isQuotientMap_cartanCentreMultiplication.surjective b
  have hImage := C.root_space_image (-α) (neg_ne_zero.mpr hα.1)
  rw [LinearMap.neg_comp] at hImage
  rw [← hImage] at hY
  obtain ⟨Y, hY, rfl⟩ := hY
  rw [C.cartanCentreMultiplication_apply, RealReductiveGroup.complexAdjoint_mul_apply,
    complexAdjoint_central (centreIdentityComponent_le_center z.property)]
  change R.complexAdjoint ((d : commutator G) : G) (P.complexInclusion Y) =
    (ζ₀ (C.cartanCentreMultiplication (d, z)) : ℂ) • P.complexInclusion Y
  rw [C.adjoint_inclusion, hζ d Y hY, hLift, map_smul]

set_option maxHeartbeats 1000000 in
/-- The compact Cartan formula extends along the central product when the numerator
characters agree with the torus character on the overlap. -/
theorem isDiscreteSeriesCharacterFormula_of_extension :
    CompactCentreCartanFormulaExtensionStatement C := by
  intro ν η χ ΘD Θ hχ hη hΘD hAgree hΘ
  classical
  let lam := C.extendCartanForm ν η
  let Δ := (D).positiveRootsOfForm C.cartan ν
  have hΔ : R.positiveRootsOfForm 𝔱 lam = (·.comp C.projection) '' Δ := by
    rw [C.positiveRootsOfForm_eq_image, C.extendCartanForm_comp_inclusion]
  have hρ : RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam) =
      (RealReductiveGroup.rho Δ).comp C.projection := by
    rw [hΔ, rho_image_comp_of_surjective _ C.projection_leftInverse.surjective]
  have hComp (α : C.cartan →ₗ[ℝ] ℂ) : (α.comp C.projection).comp C.inclusion = α := by
    ext X
    simp only [LinearMap.comp_apply, C.projection_leftInverse X]
  obtain ⟨ξ, ε, ζ, hcont, hweyl, hroot, hformula⟩ := hΘD
  have hNorm := compactCartanCharacterData D C.cartan C.cartan_compact
  have hPres (n : Nᴰ) : ∀ X ∈ C.cartan, (D).adjoint (n : commutator G) X ∈ C.cartan :=
    hNorm.2.1 _ n.property
  have hAgreeW (w : (D).compactWeylGroup C.cartan) :
      ∀ (d : B) (z : T), ((d : commutator G) : G) = (z : G) → ξ w d = χ z := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    exact hAgree n (hPres n⁻¹) _ (hweyl n (hPres n) (hPres n⁻¹)).1
  choose ξ₀ hξ₀ hξProd using fun w =>
    C.exists_cartanCharacter_of_agreement (ξ w) χ (hcont w) hχ (hAgreeW w)
  have hRootLift (β : 𝔱 →ₗ[ℝ] ℂ) : ∃ ζ₀ : B₀ →* ℂˣ, β ∈ R.positiveRootsOfForm 𝔱 lam →
      (∀ (d : B) (z : T), ζ₀ (C.cartanCentreMultiplication (d, z)) = ζ (β.comp C.inclusion) d) ∧
      ∀ (b : B₀) (Y : R.complexLieAlgebra), Y ∈ R.rootSpace 𝔱 (-β) →
        R.complexAdjoint (b : G) Y = (ζ₀ b : ℂ) • Y := by
    by_cases hβ : β ∈ R.positiveRootsOfForm 𝔱 lam
    · obtain ⟨α, hα, rfl⟩ := hΔ ▸ hβ
      rw [hComp]
      obtain ⟨ζ₀, hprod, haction⟩ := C.exists_rootCharacter_of_derived hα.1 (ζ α) (hroot α hα)
      exact ⟨ζ₀, fun _ => ⟨hprod, haction⟩⟩
    · exact ⟨1, fun h => (hβ h).elim⟩
  choose ζ₀ hζ₀ using hRootLift
  refine ⟨ξ₀ ∘ C.weylEquiv.symm, ε ∘ C.weylEquiv.symm, ζ₀, fun w => hξ₀ _, ?_, ?_, ?_⟩
  · intro n hn hn'
    obtain ⟨d, z, hdz, hw⟩ := C.exists_derivedNormalizer n
    simp only [Function.comp_apply, ← hw, Equiv.symm_apply_apply]
    obtain ⟨hDiff, hDet⟩ := hweyl d (hPres d) (hPres d⁻¹)
    have hAdjInv := C.adjoint_inv_eq_of_derivedNormalizer n d z hdz
    have hWeyl : R.weylAct 𝔱 n hn' lam =
        R.weylAct 𝔱 (C.normalizerInclusion d : G) (C.normalizer_preserves_cartan d).2 lam := by
      ext X
      simp only [RealReductiveGroup.weylAct_apply]
      exact congrArg lam (Subtype.ext (DFunLike.congr_fun hAdjInv (X : R.lieAlgebra)))
    have hShift : C.extendCartanForm ((D).weylAct C.cartan d (hPres d⁻¹) ν -
          RealReductiveGroup.rho Δ) η =
        R.weylAct 𝔱 n hn' lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam) := by
      rw [hWeyl, ← C.extendCartanForm_weylAct d (hPres d⁻¹), hρ]
      ext X
      simp only [extendCartanForm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
      abel
    refine ⟨?_, ?_⟩
    · rw [← hShift]
      exact C.isCharacterDifferential_of_cartanCentreProduct (hξProd _) hDiff hη
    · have hAdj := C.adjoint_eq_of_derivedNormalizer n d z hdz
      have hRest : (R.adjoint (n : G)).toLinearMap.restrict hn =
          (R.adjoint (C.normalizerInclusion d : G)).toLinearMap.restrict
            (C.normalizer_preserves_cartan d).1 := by
        apply LinearMap.ext
        intro X
        exact Subtype.ext (DFunLike.congr_fun hAdj (X : R.lieAlgebra))
      rw [hRest, C.weyl_det d (hPres d)]
      exact hDet
  · intro β hβ b Y hY
    exact (hζ₀ β hβ).2 b Y hY
  · intro g hg hgReg
    let b : B₀ := ⟨g, hg⟩
    obtain ⟨⟨d, z⟩, hdz⟩ := C.isQuotientMap_cartanCentreMultiplication.surjective b
    let d₀ : (D).zeroGroup := ⟨(d : commutator G), P.derived_zeroGroup.symm ▸ Subgroup.mem_top _⟩
    have hgEq : P.zeroGroupMultiplication (d₀, z) = g := by
      apply Subtype.ext
      exact congrArg (fun x : B₀ => (x : G)) hdz
    have hdReg : (D).IsRegular (d₀ : commutator G) :=
      (P.regular_iff (d : commutator G) z).mp (by
        change R.IsRegular (P.zeroGroupMultiplication (d₀, z) : G)
        rwa [hgEq])
    have hVal : Θ g = (χ z : ℂ) * ΘD d₀ := hgEq ▸ hΘ d₀ z hdReg
    have hDen : (∏ᶠ β ∈ R.positiveRootsOfForm 𝔱 lam, (1 - (ζ₀ β b : ℂ))) =
        ∏ᶠ α ∈ Δ, (1 - (ζ α d : ℂ)) := by
      have hInjective : Function.Injective (fun α : C.cartan →ₗ[ℝ] ℂ => α.comp C.projection) :=
        C.projection_leftInverse.surjective.injective_linearMapComp_right
      rw [← hdz, hΔ, finprod_mem_image hInjective.injOn]
      refine finprod_mem_congr rfl fun α hα => ?_
      have hα₀ : α.comp C.projection ∈ R.positiveRootsOfForm 𝔱 lam :=
        hΔ.symm ▸ mem_image_of_mem _ hα
      rw [(hζ₀ _ hα₀).1, hComp]
    have hNum : (∑ᶠ w : R.compactWeylGroup 𝔱,
        (ε ∘ C.weylEquiv.symm) w * ((ξ₀ ∘ C.weylEquiv.symm) w b : ℂ)) =
        (∑ᶠ w : (D).compactWeylGroup C.cartan, ε w * (ξ w d : ℂ)) * (χ z : ℂ) := by
      rw [← finsum_comp_equiv C.weylEquiv, finsum_mul, ← hdz]
      congr 1
      funext w
      simp only [Function.comp_apply, Equiv.symm_apply_apply, hξProd, Units.val_mul, mul_assoc]
    change Θ g * (∏ᶠ β ∈ R.positiveRootsOfForm 𝔱 lam, (1 - (ζ₀ β b : ℂ))) = _
    have hFormula := hformula d₀ d.property hdReg
    rw [show (⟨(d₀ : commutator G), d.property⟩ : B) = d from Subtype.ext rfl] at hFormula
    rw [hVal, hDen, hNum, mul_assoc, hFormula,
      P.target_lieSplitComponent, P.derived_lieSplitComponent, ← P.pSpace_equiv.finrank_eq]
    simp only [finrank_bot]
    ring

end Langlands.RealReductive.CompactCentreDerivedProduct.CartanData
