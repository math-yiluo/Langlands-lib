import Langlands.Representation.RealReductive.CompactCartanVermaForm
import Langlands.Representation.RealReductive.CompactCartanOppositeBasis
import Langlands.Representation.RealReductive.ZuckermanSignatureCancellation

/-! # The signature test for compact Cartan lowest Verma cohomology -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Archimedean HarishChandraPair Zuckerman Module
open Langlands.Algebra.HarishChandra Zuckerman.CochainFamily
open scoped TensorProduct ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hd : R.IsPositiveSystem 𝔱 Δ)
  {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀) (hΔ : Δ = R.positiveRootsOf 𝔱 X₀)
  (lam : 𝔱 →ₗ[ℝ] ℂ) (sig : (𝔱 →ₗ[ℝ] ℂ) → ℤ)

local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "t" => R.complexCartanInK ht
local notation "e" => R.compactWeightEquiv ht
local notation "C" => R.compactPositiveRootsFinset ht hd
local notation "D" => R.compactCartanOppositeBasis ht hd
local notation "d" => R.compactCartanLowestVermaAction Δ X₀ lam

/-- The expected compact-root denominator identity for the coefficient signature. -/
def HasVermaSignatureProduct : Prop :=
  ∀ χ, backwardProduct (fun i : C => i.val) 1 sig Finset.univ.toList χ =
    Nat.card (Partitions (Δ \ R.compactPositiveRoots Δ) (χ - (lam + rho Δ)))

include hX₀ hΔ in
theorem pairedEuler_verma_eq (hsig : R.HasVermaSignatureProduct ht hd lam sig)
    (χ : t →ₗ[ℂ] ℂ) :
    pairedEuler (D).α (fun ψ => finrank ℂ (lieHomWeightSpace ((d).comp R.kAlgebra.incl) ψ))
      Finset.univ.toList χ = pairedDifference (D).α (sig ∘ (e).symm) Finset.univ.toList χ := by
  classical
  apply pairedEuler_eq_pairedDifference
  let p : (W) →+ ℝ := { toFun := fun γ => (γ X₀).im, map_zero' := rfl, map_add' _ _ := rfl }
  have hp : ∀ γ ∈ Δ, 0 < p γ := by rw [hΔ]; exact fun _ hγ => hγ.2
  have hfin : Δ.Finite := (R.positiveRootsFinset ht hd).finite_toSet.subset
    fun _ hγ => (R.mem_positiveRootsFinset ht hd).mpr hγ
  let β : C → W := Subtype.val
  let l := (Finset.univ : Finset C).toList
  have hl : (l.map β).Nodup := List.Nodup.map Subtype.val_injective (Finset.nodup_toList _)
  have hc : {a | a ∈ l.map β} = R.compactPositiveRoots Δ := by
    ext a
    simp only [Set.mem_ofPred, List.mem_map, l, Finset.mem_toList, Finset.mem_univ, true_and, β]
    rw [← R.mem_compactPositiveRootsFinset ht hd]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.property, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  have hsub : ∀ a ∈ l.map β, a ∈ Δ := by
    intro a ha
    exact (show a ∈ R.compactPositiveRoots Δ from hc ▸ (show a ∈ {y | y ∈ l.map β} from ha)).1
  let j := (e).toLinearMap.toAddMonoidHom
  have hj : (D).α = j ∘ β := funext (R.compactCartanOppositeBasis_weight ht hd)
  have hdim : (fun ψ : t →ₗ[ℂ] ℂ => (finrank ℂ (lieHomWeightSpace ((d).comp R.kAlgebra.incl) ψ) : ℤ)) ∘ j =
      fun y => (Nat.card (Partitions Δ (y - (lam + rho Δ))) : ℤ) := by
    funext y
    exact congrArg Nat.cast (R.compactCartanLowestVerma_restricted_weight_formula ht hX₀ hΔ lam y).2
  have hjs : (sig ∘ (e).symm) ∘ j = sig := funext fun y => congrArg sig ((e).symm_apply_apply y)
  funext ψ
  obtain ⟨y, rfl⟩ := (show Function.Surjective j from (e).surjective) ψ
  rw [hj, backwardProduct_pull, backwardProduct_pull, hjs, hdim, hsig y,
    backwardProduct_translate β (-1) (fun z => Nat.card (Partitions Δ z)) (lam + rho Δ)]
  have h := backwardProduct_partitions p hp hfin _ hl hsub (y - (lam + rho Δ))
  rw [hc, backwardProduct_map] at h
  exact h

open private rho_isImaginary from Langlands.Representation.RealReductive.CompactCartanShiftCasimir

local notation "V" => R.CompactCartanLowestVerma Δ X₀ lam

theorem weightSpace_verma_restrict (χ : W) :
    lieHomWeightSpace ((d).comp R.kAlgebra.incl) (e χ) = R.compactCartanWeightSpace d χ := by
  rw [R.compactWeightEquiv_weightSpace]
  ext x
  rw [R.mem_compactCartanKWeightSpace, R.mem_compactCartanWeightSpace]
  rfl

include ht hd hΔ in
theorem verma_weight_orthogonal (him : ∀ X, (lam X).re = 0)
    {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hB : R.IsInvariantHermitian d B)
    (χ ψ : W) (hne : χ ≠ ψ) (x : V) (hx : x ∈ R.compactCartanWeightSpace d χ)
    (y : V) (hy : y ∈ R.compactCartanWeightSpace d ψ) : B x y = 0 := by
  by_cases hy0 : y = 0
  · rw [hy0, map_zero]
  obtain ⟨hk, hw, hcyc⟩ := R.compactCartanLowestVermaAction_unit hΔ lam
  have hu : R.compactCartanLowestVermaUnit Δ X₀ lam ∈ R.compactCartanWeightSpace d (lam + rho Δ) :=
    R.mem_compactCartanWeightSpace_iff_complex.mpr hw
  have hs := (R.compactCartanWeightSpaces_of_cyclic_lowestWeight ht hd hu hk hcyc).1
  obtain ⟨l, hl, hψ⟩ := hs.2 ψ ((Submodule.ne_bot_iff _).mpr ⟨y, hy, hy0⟩)
  by_contra hb
  apply hne
  ext X : 1
  have hroot : (l.sum X).re = 0 := by
    clear hψ
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := (compactCartanRootNegation R 𝔱 ht a
        (IsPositiveSystem.isRoot R 𝔱 hd (hl a (by simp)))).1 X
      simp only [List.sum_cons, LinearMap.add_apply, Complex.add_re, ha,
        ih (fun b h => hl b (List.mem_cons_of_mem _ h)), zero_add]
  have hψim : (ψ X).re = 0 := by simp [hψ, him, rho_isImaginary R ht hd, hroot]
  have hc : conj (ψ X) = -ψ X := by apply Complex.ext <;> simp [hψim]
  have h := hB.2 ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) x y
  rw [complexLieConj_tmul, map_one, R.mem_compactCartanWeightSpace.mp hx X,
    R.mem_compactCartanWeightSpace.mp hy X, map_smul, LinearMap.smul_apply, map_smulₛₗ,
    hc] at h
  simp only [smul_eq_mul, neg_mul, neg_neg] at h
  exact mul_right_cancel₀ hb h

set_option maxHeartbeats 800000 in
include hX₀ hΔ in
theorem lowestVerma_unitarizable_of_signature [ConnectedSpace G]
    (him : ∀ X, (lam X).re = 0) {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hB : R.IsInvariantHermitian d B)
    (hsig : R.HasVermaSignatureProduct ht hd lam sig)
    (hb : ∀ (χ : W) (a : ℤ), a = 1 ∨ a = -1 →
      PositiveBound (fun v : R.compactCartanWeightSpace d χ => a * (B v.val v.val).re) (a * sig χ))
    (hv : ∀ (F : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ F.Space],
      ∀ i, i ≠ (C).card → Subsingleton (relativeLieAlgebraCohomology (homAction d F) t i)) :
    R.harishChandraPair.IsUnitarizable (groupAction d t (C).card) (lieAction d t (C).card) := by
  have hn : WeightSignature ((d).comp R.kAlgebra.incl) t B (sig ∘ (e).symm) := by
    constructor
    · intro χ
      obtain ⟨ψ, rfl⟩ := (e).surjective χ
      exact (R.compactCartanLowestVerma_restricted_weight_formula ht hX₀ hΔ lam ψ).1
    · intro χ ψ h
      obtain ⟨μ, rfl⟩ := (e).surjective χ
      obtain ⟨ν, rfl⟩ := (e).surjective ψ
      rw [R.weightSpace_verma_restrict, R.weightSpace_verma_restrict]
      exact R.verma_weight_orthogonal ht hd hΔ lam him hB μ ν (fun he => h (congrArg e he))
    · intro χ a ha
      obtain ⟨μ, rfl⟩ := (e).surjective χ
      rw [R.weightSpace_verma_restrict, Function.comp_apply, LinearEquiv.symm_apply_apply]
      exact hb μ a ha
  rw [← Fintype.card_coe] at hv ⊢
  exact WeightSignature.unitarizable D hB (R.compactConj_mem_complexCartanInK ht) hn
    (fun χ => (R.pairedEuler_verma_eq ht hd hX₀ hΔ lam sig hsig χ).le)
    (R.exists_complexCartanInK_weightBasis ht) hv

end Langlands.RealReductive.RealReductiveGroup
