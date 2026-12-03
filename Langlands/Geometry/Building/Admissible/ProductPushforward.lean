import Langlands.Geometry.Building.Admissible.ProductNormalizer
import Langlands.Geometry.Building.ValuationBuildingDerivedComparison

/-! # Pushforward of root-datum valuations along a product projection -/

set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

open ValuationBuildingData (map_comp_rationalPoints)

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {T U : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} {j : U.toGrp ⟶ H}

local notation "P" => CommGroupScheme.prod T U
local notation "p₁" => CommGroupScheme.prodFst T U
local notation "p₂" => CommGroupScheme.prodSnd T U
local notation "u₁" => CommGroupScheme.prodInl T U
local notation "u₂" => CommGroupScheme.prodInr T U
local notation "I" => productTorusInclusion (T := T) (U := U) (G := G) (H := H) i j

/-! ### Points of the second factor -/

section Points

variable (G H)

/-- The inclusion `h ↦ (1, h)` on rational points. -/
abbrev inrPoints : rationalPoints H →* rationalPoints (G ⊗ H) :=
  rationalPoints.map (prodInr G H)

theorem inrPoints_injective : Function.Injective (inrPoints G H) :=
  Function.LeftInverse.injective (g := rationalPoints.map (snd G H)) (map_prodInr_snd G H)

variable {G H}

/-- A point with trivial first coordinate is the inclusion of its second coordinate. -/
theorem inrPoints_snd_of_fst_eq_one {g : rationalPoints (G ⊗ H)}
    (hg : rationalPoints.map (fst G H) g = 1) :
    inrPoints G H (rationalPoints.map (snd G H) g) = g := by
  apply (productPointsEquiv G H _).injective
  apply Prod.ext
  · change rationalPoints.map (fst G H) (inrPoints G H (rationalPoints.map (snd G H) g)) =
      rationalPoints.map (fst G H) g
    rw [map_prodInr_fst, hg]
  · exact map_prodInr_snd G H _

private theorem groupHom_zero_points {S R : CommGroupScheme (Spec (CommRingCat.of k))}
    (s : rationalPoints S.toGrp) :
    rationalPoints.map (CommGroupScheme.groupHom (0 : S ⟶ R)) s = 1 := by
  change s ≫ (CommGroupScheme.groupHom (0 : S ⟶ R)).hom.hom = 1
  rw [comp_groupHom_zero]

/-- `(1, j(s)) = I(0, s)` on rational points. -/
theorem inrPoints_map_torus (s : rationalPoints U.toGrp) :
    inrPoints G H (rationalPoints.map j s) =
      rationalPoints.map I (rationalPoints.map (CommGroupScheme.groupHom u₂) s) := by
  apply (productPointsEquiv G H _).injective
  apply Prod.ext
  · change rationalPoints.map (fst G H) (inrPoints G H (rationalPoints.map j s)) =
      rationalPoints.map (fst G H) (rationalPoints.map I _)
    have hfst : CommGroupScheme.groupHom u₂ ≫ I ≫ fst G H =
        CommGroupScheme.groupHom (0 : U ⟶ T) ≫ i := by
      rw [productTorusInclusion_fst, ← Category.assoc]
      change CommGroupScheme.groupHom (u₂ ≫ p₁) ≫ i = _
      rw [CommGroupScheme.prodInr_fst]
    rw [map_prodInr_fst]
    simpa only [← map_comp_rationalPoints, MonoidHom.comp_apply,
      groupHom_zero_points, map_one] using
      (congrArg (fun f => rationalPoints.map f s) hfst).symm
  · change rationalPoints.map (snd G H) (inrPoints G H (rationalPoints.map j s)) =
      rationalPoints.map (snd G H) (rationalPoints.map I _)
    have hsnd : CommGroupScheme.groupHom u₂ ≫ I ≫ snd G H = j := by
      rw [productTorusInclusion_snd, ← Category.assoc]
      change CommGroupScheme.groupHom (u₂ ≫ p₂) ≫ j = _
      rw [CommGroupScheme.prodInr_snd]
      exact Category.id_comp _
    rw [map_prodInr_snd]
    simpa only [← map_comp_rationalPoints, MonoidHom.comp_apply] using
      (congrArg (fun f => rationalPoints.map f s) hsnd).symm

/-- Conjugation of a point of the second factor depends only on the second coordinate. -/
theorem inrPoints_conjugation (n : rationalPoints (G ⊗ H)) (u : rationalPoints H) :
    n⁻¹ * inrPoints G H u * n = inrPoints G H
      ((rationalPoints.map (snd G H) n)⁻¹ * u * rationalPoints.map (snd G H) n) := by
  have hfst : rationalPoints.map (fst G H) (n⁻¹ * inrPoints G H u * n) = 1 := by
    rw [map_mul, map_mul, map_inv, map_prodInr_fst, mul_one, inv_mul_cancel]
  simpa only [map_mul, map_inv, map_prodInr_snd] using
    (inrPoints_snd_of_fst_eq_one hfst).symm

end Points

/-! ### Roots and root groups of the second factor -/

section Roots

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom (G ⊗ H).X.hom]
  [Smooth G.X.hom] [Smooth H.X.hom] [Smooth (G ⊗ H).X.hom]

private theorem prodSnd_comp_injective :
    Function.Injective (fun b : characterLattice U => p₂ ≫ b) := by
  intro a b hab
  simpa only [← Category.assoc, CommGroupScheme.prodInr_snd, Category.id_comp] using
    congrArg (fun c => u₂ ≫ c) hab

/-- A character pulled back from the second torus is a root of the product exactly when it is
a root of the second factor. -/
theorem prodSnd_comp_mem_relativeRoots_iff (hT : IsSplitTorus T.toGrp)
    (hU : IsSplitTorus U.toGrp) (b : characterLattice U) :
    p₂ ≫ b ∈ relativeRoots I ↔ b ∈ relativeRoots j := by
  rw [relativeRoots_tensor hT hU]
  constructor
  · rintro (⟨a, ha, he⟩ | ⟨b', hb', he⟩)
    · exfalso
      have h0 : b = 0 := by
        have := congrArg (fun c => u₂ ≫ c) he
        simp only [← Category.assoc, CommGroupScheme.prodInr_fst,
          CommGroupScheme.prodInr_snd, Category.id_comp, Limits.zero_comp] at this
        exact this.symm
      have hb0 : p₂ ≫ b = 0 := by rw [h0, Limits.comp_zero]
      exact (mem_relativeRoots.mp (show p₂ ≫ b ∈ relativeRoots I from by
        rw [relativeRoots_tensor hT hU]; exact Or.inl ⟨a, ha, he⟩)).1 hb0
    · exact (prodSnd_comp_injective he) ▸ hb'
  · intro hb
    exact Or.inr ⟨b, hb, rfl⟩

variable [IsSeparated G.X.hom]

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom (G ⊗ H).X.hom]
    [Smooth G.X.hom] [Smooth H.X.hom] [Smooth (G ⊗ H).X.hom] in
/-- The inclusion of the second factor identifies root groups of pulled-back characters. -/
theorem inrPoints_mem_rootGroupPoints_iff (hU : IsSplitTorus U.toGrp)
    {b : characterLattice U} (hb : b ≠ 0) (u : rationalPoints H) :
    inrPoints G H u ∈ rootGroupPoints I (p₂ ≫ b) ↔ u ∈ rootGroupPoints j b := by
  have h := mem_relativeRootSubgroup_tensor_snd_iff (i := i) (j := j) hU hb
    (V := Over.mk (𝟙 (Spec (CommRingCat.of k)))) (inrPoints G H u)
  change _ ↔ rationalPoints.map (fst G H) (inrPoints G H u) = 1 ∧
    rationalPoints.map (snd G H) (inrPoints G H u) ∈ rootGroupPoints j b at h
  rw [map_prodInr_fst, map_prodInr_snd] at h
  exact h.trans (and_iff_right rfl)

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom (G ⊗ H).X.hom]
    [Smooth G.X.hom] [Smooth H.X.hom] [Smooth (G ⊗ H).X.hom] in
/-- Every point of the root group of a pulled-back character comes from the second factor. -/
theorem exists_inrPoints_of_mem_rootGroupPoints (hU : IsSplitTorus U.toGrp)
    {b : characterLattice U} (hb : b ≠ 0) {g : rationalPoints (G ⊗ H)}
    (hg : g ∈ rootGroupPoints I (p₂ ≫ b)) :
    ∃ u ∈ rootGroupPoints j b, inrPoints G H u = g := by
  have h := (mem_relativeRootSubgroup_tensor_snd_iff (i := i) (j := j) hU hb
    (V := Over.mk (𝟙 (Spec (CommRingCat.of k)))) g).mp hg
  exact ⟨rationalPoints.map (snd G H) g, h.2, inrPoints_snd_of_fst_eq_one h.1⟩

end Roots

/-! ### The pushed-forward family -/

namespace RootFunctionFamily

/-- The pushforward `b ↦ (u ↦ φ_{b ∘ p₂}(1, u))` of a family of root functions on the product
torus to the second factor. -/
def productPushforward (φ : RootFunctionFamily P (G ⊗ H)) : RootFunctionFamily U H :=
  ⟨fun b u => φ (p₂ ≫ b) (inrPoints G H u)⟩

@[simp] theorem productPushforward_apply (φ : RootFunctionFamily P (G ⊗ H))
    (b : characterLattice U) (u : rationalPoints H) :
    productPushforward φ b u = φ (p₂ ≫ b) (inrPoints G H u) :=
  rfl

/-- Translation by `v ∈ V(T × U)` pushes forward to translation by its second coordinate. -/
theorem productPushforward_vadd (φ : RootFunctionFamily P (G ⊗ H)) (v : V P) :
    productPushforward (v +ᵥ φ) = cocharacterMapReal p₂ v +ᵥ productPushforward φ := by
  ext b u
  rw [productPushforward_apply, vadd_apply, vadd_apply, productPushforward_apply,
    eval_cocharacterMapReal]

variable [Mono j.hom.hom.left]
  [Mono (productTorusInclusion (T := T) (U := U) i j).hom.hom.left]

/-- The family projection intertwines the normalizer actions. -/
theorem productPushforward_smul (hT : IsSplitTorus T.toGrp)
    (n : normalizerPoints I) (φ : RootFunctionFamily P (G ⊗ H)) :
    productPushforward (n • φ) = productNormalizerSnd hT n • productPushforward φ := by
  ext b u
  rw [productPushforward_apply, smul_apply, smul_apply, productPushforward_apply,
    weylAction_productNormalizerSnd hT, map_inv, inrPoints_conjugation,
    productNormalizerSnd_val]

end RootFunctionFamily

open RootFunctionFamily

section Valuation

variable [IsAffineHom G.X.hom] [hAffH : IsAffineHom H.X.hom] [hAffP : IsAffineHom (G ⊗ H).X.hom]
  [Smooth G.X.hom] [Smooth H.X.hom] [Smooth (G ⊗ H).X.hom] [IsSeparated G.X.hom]
  [IsSeparated H.X.hom]
  [hJ : Mono j.hom.hom.left] [hI : Mono (productTorusInclusion (T := T) (U := U) i j).hom.hom.left]
  (hT : IsSplitTorus T.toGrp) (hU : IsSplitTorus U.toGrp)

include hU in
omit [IsAffineHom G.X.hom] hAffH hAffP [Smooth G.X.hom] [Smooth H.X.hom]
  [Smooth (G ⊗ H).X.hom] [IsSeparated H.X.hom] [Mono j.hom.hom.left] hI in
/-- Filtration membership for the pushforward. -/
theorem mem_rootFiltration_productPushforward_iff (φ : RootFunctionFamily P (G ⊗ H))
    {b : characterLattice U} (hb : b ≠ 0) (r : ℝ) (u : rationalPoints H) :
    u ∈ rootFiltration j (productPushforward φ) b r ↔
      inrPoints G H u ∈ rootFiltration I φ (p₂ ≫ b) r := by
  rw [mem_rootFiltration, mem_rootFiltration, productPushforward_apply,
    inrPoints_mem_rootGroupPoints_iff hU hb]

include hU in
omit [IsAffineHom G.X.hom] hAffH hAffP [Smooth G.X.hom] [Smooth H.X.hom]
  [Smooth (G ⊗ H).X.hom] [IsSeparated H.X.hom] [Mono j.hom.hom.left] hI in
/-- The second-factor inclusion maps each pushed-forward filtration onto the product one. -/
theorem image_rootFiltration_productPushforward (φ : RootFunctionFamily P (G ⊗ H))
    {b : characterLattice U} (hb : b ≠ 0) (r : ℝ) :
    inrPoints G H '' rootFiltration j (productPushforward φ) b r =
      rootFiltration I φ (p₂ ≫ b) r := by
  ext g
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_rootFiltration_productPushforward_iff hU φ hb r u).mp hu
  · intro hg
    obtain ⟨u, -, rfl⟩ := exists_inrPoints_of_mem_rootGroupPoints hU hb hg.1
    exact ⟨u, (mem_rootFiltration_productPushforward_iff hU φ hb r u).mpr hg, rfl⟩

omit [IsSeparated H.X.hom] [Mono j.hom.hom.left] hI in
private theorem not_neg_ray_prodSnd {a b : characterLattice U}
    (hab : ∀ t : ℝ, 0 < t → ((1 : ℝ) ⊗ₜ[ℤ] b : Vstar U) ≠ -(t • (1 : ℝ) ⊗ₜ[ℤ] a))
    (t : ℝ) (ht : 0 < t) :
    ((1 : ℝ) ⊗ₜ[ℤ] (p₂ ≫ b) : Vstar P) ≠ -(t • (1 : ℝ) ⊗ₜ[ℤ] (p₂ ≫ a)) := by
  intro he
  apply hab t ht
  let ρ : characterLattice P →ₗ[ℤ] characterLattice U :=
    (Preadditive.leftComp (Gm (Spec (CommRingCat.of k))) u₂).toIntLinearMap
  have hρ : ∀ c : characterLattice U, ρ (p₂ ≫ c) = c := fun c => by
    change u₂ ≫ p₂ ≫ c = c
    rw [← Category.assoc, CommGroupScheme.prodInr_snd, Category.id_comp]
  have h := congrArg (LinearMap.lTensor ℝ ρ) he
  rw [TensorProduct.smul_tmul', ← TensorProduct.neg_tmul] at h ⊢
  simpa only [LinearMap.lTensor_tmul, hρ] using h

section RootDatumValuation

variable {φ : RootFunctionFamily (CommGroupScheme.prod T U) (G ⊗ H)}
include hT hU
omit [IsSeparated H.X.hom]

/-- The pushforward of a valuation of the root datum of the product is a valuation of the root
datum of the second factor (KP Definition 6.1.2, axioms V 0–V 5). -/
theorem isRootDatumValuation_productPushforward
    (hφ : IsRootDatumValuation (S := P) (G := G ⊗ H) I φ) :
    IsRootDatumValuation j (RootFunctionFamily.productPushforward φ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb u
    exact hφ.eq_top_of_not_mem_roots _ (fun h => hb ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mp h)) _
  · intro b hb u hu
    exact hφ.eq_top_of_not_mem _ ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb) _
      (fun h => hu ((inrPoints_mem_rootGroupPoints_iff hU hb.1 u).mp h))
  · intro b hb
    have himage : productPushforward φ b '' (rootGroupPoints j b : Set (rationalPoints H)) =
        φ (p₂ ≫ b) '' (rootGroupPoints I (p₂ ≫ b) : Set (rationalPoints (G ⊗ H))) := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨inrPoints G H u, (inrPoints_mem_rootGroupPoints_iff hU hb.1 u).mpr hu, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨u, hu, rfl⟩ := exists_inrPoints_of_mem_rootGroupPoints hU hb.1 hg
        exact ⟨u, hu, rfl⟩
    rw [himage]
    exact hφ.three_le_encard _ ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb)
  · intro b hb r
    rw [mem_rootFiltration_productPushforward_iff hU φ hb.1, map_one]
    exact hφ.one_mem _ ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb) r
  · intro b hb r u u' hu hu'
    rw [mem_rootFiltration_productPushforward_iff hU φ hb.1] at hu hu' ⊢
    rw [map_mul]
    exact hφ.mul_mem _ ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb) r _ _ hu hu'
  · intro b hb r u hu
    rw [mem_rootFiltration_productPushforward_iff hU φ hb.1] at hu ⊢
    rw [map_inv]
    exact hφ.inv_mem _ ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb) r _ hu
  · intro b hb u hu
    rw [productPushforward_apply,
      hφ.eq_top_iff _ ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb) _
        ((inrPoints_mem_rootGroupPoints_iff hU hb.1 u).mpr hu)]
    exact (inrPoints_injective G H).eq_iff' (map_one _)
  · intro b hb n hn
    let m := productNormalizerInr (i := i) n
    have hm : RealizesReflection I (p₂ ≫ b) m := realizesReflection_productNormalizerInr hT hn
    obtain ⟨c, hc⟩ := hφ.reflection _ ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb) m hm
    refine ⟨c, fun u hu hu1 => ?_⟩
    have h := hc (inrPoints G H u) ((inrPoints_mem_rootGroupPoints_iff hU hb.1 u).mpr hu)
      (fun h1 => hu1 ((inrPoints_injective G H).eq_iff' (map_one _) |>.mp h1))
    rw [productPushforward_apply, productPushforward_apply, Preadditive.comp_neg, map_mul,
      map_mul, map_inv]
    exact h
  · intro a ha b hb hab r s
    rw [← Subgroup.map_le_map_iff_of_injective (inrPoints_injective G H),
      Subgroup.map_commutator, MonoidHom.map_closure, MonoidHom.map_closure,
      MonoidHom.map_closure, image_rootFiltration_productPushforward hU φ ha.1,
      image_rootFiltration_productPushforward hU φ hb.1]
    refine (hφ.commutator _ ((prodSnd_comp_mem_relativeRoots_iff hT hU a).mpr ha) _
      ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb) (not_neg_ray_prodSnd hab) r s).trans
      (Subgroup.closure_mono ?_)
    intro g hg
    simp only [Set.mem_iUnion] at hg
    obtain ⟨p, q, hp, hq, hroot, hg⟩ := hg
    have hc : p • (p₂ ≫ a) + q • (p₂ ≫ b) = p₂ ≫ (p • a + q • b) := by
      rw [Preadditive.comp_add, Preadditive.comp_nsmul, Preadditive.comp_nsmul]
    rw [hc] at hroot hg
    have hroot' := (prodSnd_comp_mem_relativeRoots_iff hT hU _).mp hroot
    simp only [Set.image_iUnion, Set.mem_iUnion]
    refine ⟨p, q, hp, hq, hroot', ?_⟩
    rw [image_rootFiltration_productPushforward hU φ hroot'.1]
    exact hg
  · intro b hb h2b u hu
    have h2b' : 2 • (p₂ ≫ b) ∈ relativeRoots I := by
      rw [← Preadditive.comp_nsmul]
      exact (prodSnd_comp_mem_relativeRoots_iff hT hU _).mpr h2b
    rw [productPushforward_apply, productPushforward_apply, Preadditive.comp_nsmul]
    exact hφ.double _ ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb) h2b' _
      (by
        rw [← Preadditive.comp_nsmul]
        exact (inrPoints_mem_rootGroupPoints_iff hU h2b.1 u).mpr hu)
  · intro b hb u hu hu1 u' hu' u'' hu'' hn
    have hb' : -b ≠ 0 := neg_ne_zero.mpr hb.1
    have hneg : ∀ w ∈ rootGroupPoints j (-b),
        inrPoints G H w ∈ rootGroupPoints I (-(p₂ ≫ b)) := fun w hw => by
      rw [← Preadditive.comp_neg]
      exact (inrPoints_mem_rootGroupPoints_iff hU hb' w).mpr hw
    have hn' : inrPoints G H u' * inrPoints G H u * inrPoints G H u'' ∈ normalizerPoints I := by
      rw [← map_mul, ← map_mul]
      exact (productNormalizerInr (i := i) ⟨_, hn⟩).2
    have h := hφ.opposite _ ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb) _
      ((inrPoints_mem_rootGroupPoints_iff hU hb.1 u).mpr hu)
      (fun h1 => hu1 ((inrPoints_injective G H).eq_iff' (map_one _) |>.mp h1))
      _ (hneg u' hu') _ (hneg u'' hu'') hn'
    rw [productPushforward_apply, productPushforward_apply, Preadditive.comp_neg]
    exact h

end RootDatumValuation

include hT hU in
omit [IsSeparated H.X.hom] [Mono j.hom.hom.left] hI in
/-- Pushing forward preserves compatibility with the split torus over the same valued field. -/
theorem IsSplitTorusCompatible.productPushforward {ω : kˣ → ℝ}
    {φ : RootFunctionFamily P (G ⊗ H)} (hφ : IsSplitTorusCompatible I ω φ) :
    IsSplitTorusCompatible j ω (RootFunctionFamily.productPushforward φ) := by
  intro b hb s u hu
  have hχ : characterRestrict (CommGroupScheme.groupHom u₂)
      ((rationalCharacters.equivCharacterLattice P).symm (p₂ ≫ b)) =
      (rationalCharacters.equivCharacterLattice U).symm b := by
    apply (rationalCharacters.equivCharacterLattice U).injective
    change u₂ ≫ p₂ ≫ b = b
    rw [← Category.assoc, CommGroupScheme.prodInr_snd, Category.id_comp]
  have heval :
      rationalCharacterEval ((rationalCharacters.equivCharacterLattice P).symm (p₂ ≫ b))
          (rationalPoints.map (CommGroupScheme.groupHom u₂) s) =
        rationalCharacterEval ((rationalCharacters.equivCharacterLattice U).symm b) s := by
    rw [← rationalCharacterEval_characterRestrict, hχ]
  rw [productPushforward_apply, productPushforward_apply, map_mul, map_mul, map_inv,
    inrPoints_map_torus, ← heval]
  exact hφ (p₂ ≫ b) ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb) _ _
    ((inrPoints_mem_rootGroupPoints_iff hU hb.1 u).mpr hu)

end Valuation

end Langlands.Geometry.Building
