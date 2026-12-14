import Langlands.Representation.RealReductive.CompactVermaRootEntries
import Langlands.Representation.RealReductive.ZuckermanWeightDualBasis
import Langlands.Representation.RealReductive.CompactCartanVermaSimple

/-! # The contragredient basis of a lowest Verma module -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Module Zuckerman
open scoped ComplexConjugate TensorProduct
open private opposite_sorted_basis_bijOn from
  Langlands.Representation.RealReductive.CompactCartanLowestVermaWeights
open private rho_isImaginary from Langlands.Representation.RealReductive.CompactCartanShiftCasimir
open private verma_finite_weights from Langlands.Representation.RealReductive.ZuckermanVermaAdmissible

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {X₀ : 𝔱} (hX : R.IsRegularElement 𝔱 X₀)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ = R.positiveRootsOf 𝔱 X₀) (lam : 𝔱 →ₗ[ℝ] ℂ)

local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "L" => R.complexLieAlgebra
local notation "t" => R.complexCartanInK ht
local notation "d" => R.compactCartanLowestVermaAction Δ X₀ lam
local notation "X" => -Complex.I • R.complexCartanOne (-X₀)
local notation "ν" => R.complexCartanForm (lam + rho Δ)
local notation "hab" => R.isLieAbelian_complexCartan (And.left ht)

variable (B : SortedWeightBasis (R.complexCartanSubalgebra 𝔱) (-Complex.I • R.complexCartanOne (-X₀)))
  (α : Fin B.n → 𝔱 →ₗ[ℝ] ℂ) (hw : ∀ i, B.w i = R.complexCartanForm (α i))
  (hb : ∀ i, B.b i ∈ R.cartanRootSpace 𝔱 (α i))
  (hc : ∀ β, R.IsRoot 𝔱 β → ∃ i, α i = β)

local notation "K" => B.NegativeLetterIndex
local notation "Z" => B.negativeLetterBasis hab ν
local notation "wt" => R.compactVermaWeight (Δ := Δ) ht lam B α
local notation "V" => R.CompactCartanLowestVerma Δ X₀ lam
local notation "hd" => (Exists.intro X₀ (And.intro hX hΔ) : R.IsPositiveSystem 𝔱 Δ)

/-- The weight of an ordered monomial on the original real Cartan. -/
def vermaMonomialForm (m : K → ℕ) : W :=
  lam + rho Δ + ∑ k : K, m k • α k.val

local notation "γ" => R.vermaMonomialForm (Δ := Δ) lam B α

theorem compactWeightEquiv_vermaMonomialForm (m : K → ℕ) :
    R.compactWeightEquiv ht (γ m) = wt m := by
  simp only [vermaMonomialForm, compactVermaWeight, map_add, map_sum, map_nsmul]

include ht hw hb hc in
private theorem vermaMonomialForm_imaginary (him : ∀ Y, ((lam + rho Δ) Y).re = 0)
    (m : K → ℕ) (Y : 𝔱) : (γ m Y).re = 0 := by
  have ha (k : K) : (α k.val Y).re = 0 := by
    have hpos := (opposite_sorted_basis_bijOn R X₀ B α hw hb hc).mapsTo k.property
    exact (compactCartanRootNegation R 𝔱 ht _ hpos.1).1 Y
  simp [vermaMonomialForm, LinearMap.sum_apply, Complex.re_sum, ha, Complex.mul_re]
  exact him Y

include hw in
private theorem vermaMonomialForm_apply (m : K → ℕ) (Y : 𝔱) :
    d ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) (Z m) = γ m Y • Z m := by
  have he := R.compactVermaWeight_apply (Δ := Δ) ht lam B α hw m
    (R.complexCartanInKEquiv ht (R.complexCartanOne Y))
  rw [← R.compactWeightEquiv_vermaMonomialForm, R.compactWeightEquiv_apply,
    R.complexCartanForm_one] at he
  exact he

include hw hb hc in
private theorem vermaMonomialForm_orthogonal (him : ∀ Y, ((lam + rho Δ) Y).re = 0)
    {F : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hF : R.IsNormalizedLowestVermaForm Δ X₀ lam F)
    (m n : K → ℕ) (hne : F (Z m) (Z n) ≠ 0) : wt m = wt n := by
  rw [← R.compactWeightEquiv_vermaMonomialForm, ← R.compactWeightEquiv_vermaMonomialForm]
  apply congrArg (R.compactWeightEquiv ht)
  apply LinearMap.ext
  intro Y
  have himn := R.vermaMonomialForm_imaginary ht lam B α hw hb hc him n Y
  have hconj : conj (γ n Y) = -γ n Y := by apply Complex.ext <;> simp [himn]
  have he := hF.1.2 ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) (Z m) (Z n)
  rw [complexLieConj_tmul, map_one, R.vermaMonomialForm_apply ht lam B α hw,
    R.vermaMonomialForm_apply ht lam B α hw, map_smul, LinearMap.smul_apply,
    map_smulₛₗ, hconj, neg_smul (γ n Y), neg_neg] at he
  exact smul_left_injective ℂ hne he

set_option maxHeartbeats 600000 in
include hw hb hc hX hΔ in
/-- A weight basis for which the support of each action matrix is the transpose
of the support of the conjugate Lie algebra element in the ordered basis. -/
theorem exists_compactVermaDual (him : ∀ Y, (lam Y).re = 0) (hdom : R.IsDominant 𝔱 Δ lam) :
    ∃ c : Basis (K → ℕ) ℂ V,
      (∀ m (Y : t), (d).comp R.kAlgebra.incl (Y : R.kAlgebra) (c m) = wt m Y • c m) ∧
      ∀ (a : L) m n, c.coord m (d a (c n)) ≠ 0 ↔
        (Z).coord n (d (R.complexLieConj a) (Z m)) ≠ 0 := by
  have him' : ∀ Y, ((lam + rho Δ) Y).re = 0 := by
    intro Y
    rw [LinearMap.add_apply, Complex.add_re, him, rho_isImaginary R ht hd, add_zero]
  obtain ⟨F, hF⟩ := R.exists_normalizedLowestVermaForm ht hd hX hΔ him'
  have hs := R.isSimpleLowestVerma ht hd hX hΔ him hdom
  obtain ⟨c, hwc, -, htr⟩ := exists_weightDualBasis (Z) (wt)
    (R.compactVermaWeight_apply (Δ := Δ) ht lam B α hw) (verma_finite_weights R ht hX hΔ lam)
    F (hs.injective_form hF) (R.vermaMonomialForm_orthogonal ht lam B α hw hb hc him' hF)
  exact ⟨c, hwc, fun a => htr _ _ (hF.1.2 a)⟩

end Langlands.RealReductive.RealReductiveGroup
