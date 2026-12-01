import Langlands.AbelianScheme.CrossCupInjective
import Langlands.AbelianScheme.ArtinianFunctionDualCocycle
import Langlands.AlgebraicGeometry.AffineDeRhamCrossCupFunctionPairing

/-! # The function block of a cross tensor refining to a first Chern class -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open Langlands.AlgebraicGeometry.AffineCechDeRham
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

section Separation

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Module.Free R M] [Module.Free R N]

/-- Pairs of functionals separate the points of a tensor product of free modules. -/
theorem tensor_eq_zero_of_forall_dual (s : M ⊗[R] N)
    (h : ∀ (φ : Module.Dual R M) (ψ : Module.Dual R N),
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ φ ψ) s = 0) : s = 0 := by
  let bM := Module.Free.chooseBasis R M
  let bN := Module.Free.chooseBasis R N
  let b := bM.tensorProduct bN
  apply b.repr.injective
  rw [map_zero]
  ext ⟨i, j⟩
  have hf : (Finsupp.lapply (i, j)) ∘ₗ b.repr.toLinearMap =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (bM.coord i) (bN.coord j)) :=
    TensorProduct.ext' fun m n => by
      simp [b, Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.coord_apply, mul_comm]
  have hs := LinearMap.congr_fun hf s
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe] at hs
  rw [hs, Finsupp.zero_apply]
  exact h _ _

end Separation

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (A B : AbelianScheme (Spec (CommRingCat.of R)))

local notation "hP" => abelianProductIsPullback A B
set_option quotPrecheck false in
local notation "πPr" => (A.X ⊗ B.X).hom

section Involutive

variable (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]
  (α : U.I₀ → U.I₀) (hα : ∀ i, coverOpens U i ≤ ι[A.X].left ⁻¹ᵁ coverOpens U (α i))
  (β : V.I₀ → V.I₀) (hβ : ∀ i, coverOpens V i ≤ ι[B.X].left ⁻¹ᵁ coverOpens V (β i))
  (hαinv : Function.Involutive α) (hβinv : Function.Involutive β)

set_option quotPrecheck false in
local notation "κ" => crossCupH1 (πP := πPr) rfl (hP) U V

include hα hβ hαinv hβinv in
set_option maxHeartbeats 2000000 in
/-- On inversion-compatible covers, a tensor whose cross cup product refines
to a first Chern class has vanishing function block. -/
theorem toStructureH1_map_eq_zero_of_inversionCovers
    (L : Langlands.AlgebraicGeometry.Picard.LineBundle (A.X ⊗ B.X).left)
    (t : H1 A.X.hom U ⊗[R] H1 B.X.hom V)
    (ht : RefinesToFirstChern (πPr) (productAffineCover (hP) U V) L (κ t)) :
    TensorProduct.map (toStructureH1 A.X.hom U) (toStructureH1 B.X.hom V) t = 0 := by
  obtain ⟨n, hn, ⟨E⟩⟩ := exists_abelianProductFrame A B
  have : Fintype n := Fintype.ofFinite n
  have : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  have : Fintype U.I₀ := Fintype.ofFinite U.I₀
  have : Fintype V.I₀ := Fintype.ofFinite V.I₀
  have : DecidableEq U.I₀ := Classical.decEq _
  have : DecidableEq V.I₀ := Classical.decEq _
  have := structureH1_free_artinian A U
  have := structureH1_free_artinian B V
  apply tensor_eq_zero_of_forall_dual
  intro φ ψ
  obtain ⟨φ', hφ₀, hφ'⟩ := exists_functionCochain_dual A U α hα hαinv φ
  obtain ⟨ψ', hψ₀, hψ'⟩ := exists_functionCochain_dual B V β hβ hβinv ψ
  have key : functionPairingH2 (πP := πPr) rfl (hP) U V φ' ψ' hφ₀ hψ₀ ∘ₗ κ =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ φ ψ) ∘ₗ
        TensorProduct.map (toStructureH1 A.X.hom U) (toStructureH1 B.X.hom V) := by
    apply TensorProduct.ext'
    intro x y
    obtain ⟨x, rfl⟩ := (boundaries A.X.hom U).mkQ_surjective x
    obtain ⟨y, rfl⟩ := (boundaries B.X.hom V).mkQ_surjective y
    have h₁ := functionPairingH2_crossCupH1_tmul (πP := πPr) rfl (hP) U V φ' ψ' hφ₀ hψ₀ x y
    have h₂ := hφ' (forgetFormsCocycle A.X.hom U x)
    have h₃ := hψ' (forgetFormsCocycle B.X.hom V y)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      toStructureH1_class, toStructureH1_class, ← h₂, ← h₃]
    rfl
  have h := LinearMap.congr_fun key t
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← h]
  exact functionPairingH2_eq_zero_of_refinesToFirstChern (πP := πPr) rfl (hP) U V φ' ψ' hφ₀ hψ₀
    E L _ ht

end Involutive

variable (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]

set_option quotPrecheck false in
local notation "κ" => crossCupH1 (πP := πPr) rfl (hP) U V

set_option maxHeartbeats 4000000 in
/-- A tensor of first de Rham classes of two abelian schemes whose cross cup
product refines to the first Chern class of a line bundle on the product has
vanishing function block. -/
theorem toStructureH1_map_eq_zero_of_refinesToFirstChern
    (L : Langlands.AlgebraicGeometry.Picard.LineBundle (A.X ⊗ B.X).left)
    (t : H1 A.X.hom U ⊗[R] H1 B.X.hom V)
    (ht : RefinesToFirstChern (πPr) (productAffineCover (hP) U V) L (κ t)) :
    TensorProduct.map (toStructureH1 A.X.hom U) (toStructureH1 B.X.hom V) t = 0 := by
  let U₀ := inversionCover A U
  let V₀ := inversionCover B V
  let a := inversionOriginalChart A U
  let b := inversionOriginalChart B V
  have hU := deRhamRefinement_bijective A U U₀ a (inversionOriginalChart_le A U)
  have hV := deRhamRefinement_bijective B V V₀ b (inversionOriginalChart_le B V)
  obtain ⟨t₀, rfl⟩ := TensorProduct.map_surjective hU.2 hV.2 t
  have k := refinementH2_crossCupH1 (πP := πPr) rfl (hP) U₀ V₀ U V a (fun _ => le_rfl) b
    (fun _ => le_rfl) t₀
  have ht₀ : RefinesToFirstChern (πPr) (productAffineCover (hP) U₀ V₀) L
      (crossCupH1 (πP := πPr) rfl (hP) U₀ V₀ t₀) := by
    obtain ⟨V₁, hV₁, ρ, hρ, e, he⟩ := ht
    have hab := productAffineCover_refine (hP) U₀ V₀ U V a (fun _ => le_rfl) b (fun _ => le_rfl)
    exact ⟨V₁, hV₁, _, _, e, (refinementH2_comp (πPr) (productAffineCover (hP) U₀ V₀)
      (productAffineCover (hP) U V) V₁ (Prod.map a b) hab ρ hρ _).symm.trans
        ((congrArg (refinementH2 (πPr) (productAffineCover (hP) U V) V₁ ρ hρ) k).trans he)⟩
  have h₀ := toStructureH1_map_eq_zero_of_inversionCovers A B U₀ V₀
    (swapChart U ι[A.X].left) (doubledCover_le_preimage U ι[A.X].left (inversion_left_sq A))
    (swapChart V ι[B.X].left) (doubledCover_le_preimage V ι[B.X].left (inversion_left_sq B))
    (swapChart_swapChart U ι[A.X].left) (swapChart_swapChart V ι[B.X].left) L t₀ ht₀
  let sA := (structureH1Equiv A.X.hom U).symm.toLinearMap ∘ₗ
    (structureH1Equiv A.X.hom U₀).toLinearMap
  let sB := (structureH1Equiv B.X.hom V).symm.toLinearMap ∘ₗ
    (structureH1Equiv B.X.hom V₀).toLinearMap
  have eA : toStructureH1 A.X.hom U ∘ₗ
      schemePullbackH1 (𝟙 A.X.left) (Category.id_comp A.X.hom) a (inversionOriginalChart_le A U) =
      sA ∘ₗ toStructureH1 A.X.hom U₀ := by
    apply LinearMap.ext
    intro x
    change _ = (structureH1Equiv A.X.hom U).symm _
    rw [LinearEquiv.eq_symm_apply]
    exact deRhamRefinement_structure A U U₀ a (inversionOriginalChart_le A U) x
  have eB : toStructureH1 B.X.hom V ∘ₗ
      schemePullbackH1 (𝟙 B.X.left) (Category.id_comp B.X.hom) b (inversionOriginalChart_le B V) =
      sB ∘ₗ toStructureH1 B.X.hom V₀ := by
    apply LinearMap.ext
    intro x
    change _ = (structureH1Equiv B.X.hom V).symm _
    rw [LinearEquiv.eq_symm_apply]
    exact deRhamRefinement_structure B V V₀ b (inversionOriginalChart_le B V) x
  have e₁ := LinearMap.congr_fun (TensorProduct.map_comp (toStructureH1 A.X.hom U)
    (toStructureH1 B.X.hom V)
    (schemePullbackH1 (𝟙 A.X.left) (Category.id_comp A.X.hom) a (inversionOriginalChart_le A U))
    (schemePullbackH1 (𝟙 B.X.left) (Category.id_comp B.X.hom) b (inversionOriginalChart_le B V)))
    t₀
  have e₂ := LinearMap.congr_fun (TensorProduct.map_comp sA sB (toStructureH1 A.X.hom U₀)
    (toStructureH1 B.X.hom V₀)) t₀
  rw [LinearMap.comp_apply] at e₁ e₂
  rw [← e₁, eA, eB, e₂, h₀, map_zero]

end Langlands.AbelianScheme
