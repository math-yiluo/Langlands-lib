import Langlands.Representation.RealReductive.CompactCartanLowestKTypeDominance
import Langlands.Representation.RealReductive.CompactKHighestWeight
import Langlands.Representation.Archimedean.SpecialLinearHighestWeight
import Mathlib.Algebra.Lie.Weights.Chain

/-! # Root operators for the compact Lie algebra -/

noncomputable section

open LieAlgebra Langlands.Archimedean.SpecialLinearWeights

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V]

local notation "L" => R.complexLieAlgebra
local notation "K" => R.kAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱

open private lie_eq_complexCartanForm from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
open private exists_isSl2Triple_ellipticCartan from
  Langlands.Representation.RealReductive.EllipticCartanRootAlgebra

/-- The Cartan weight space in a representation of the compact Lie algebra. -/
def compactCartanKWeightSpace (h𝔱 : R.IsCompactCartan 𝔱)
    (d : K →ₗ⁅ℂ⁆ Module.End ℂ V) (ν : 𝔱 →ₗ[ℝ] ℂ) : Submodule ℂ V :=
  ⨅ X : 𝔱, (d (R.complexCartanInKEquiv h𝔱 (R.complexCartanOne X))).eigenspace (ν X)

theorem mem_compactCartanKWeightSpace (h𝔱 : R.IsCompactCartan 𝔱)
    {d : K →ₗ⁅ℂ⁆ Module.End ℂ V} {ν : 𝔱 →ₗ[ℝ] ℂ} {x : V} :
    x ∈ R.compactCartanKWeightSpace h𝔱 d ν ↔
      ∀ X : 𝔱, d (R.complexCartanInKEquiv h𝔱 (R.complexCartanOne X)) x = ν X • x := by
  simp only [compactCartanKWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem mem_compactCartanKWeightSpace_iff_complex (h𝔱 : R.IsCompactCartan 𝔱)
    {d : K →ₗ⁅ℂ⁆ Module.End ℂ V} {ν : 𝔱 →ₗ[ℝ] ℂ} {x : V} :
    x ∈ R.compactCartanKWeightSpace h𝔱 d ν ↔
      ∀ Y : H, d (R.complexCartanInKEquiv h𝔱 Y) x = R.complexCartanForm ν Y • x := by
  rw [R.mem_compactCartanKWeightSpace h𝔱]
  constructor
  · intro hx
    let e := R.complexCartanInKEquiv h𝔱
    let f := (LinearMap.applyₗ (R := ℂ) x).comp
      (d.toLinearMap.comp ((R.complexCartanInK h𝔱).incl.toLinearMap.comp e.toLinearMap))
    let g := (LinearMap.toSpanSingleton ℂ V x).comp (R.complexCartanForm ν)
    have hfg : f = g := by
      apply R.complexCartan_ext
      intro X
      change d (e (R.complexCartanOne X)) x = R.complexCartanForm ν (R.complexCartanOne X) • x
      rw [R.complexCartanForm_one]
      exact hx X
    exact fun Y => DFunLike.congr_fun hfg Y
  · intro hx X
    simpa only [R.complexCartanForm_one] using hx (R.complexCartanOne X)

theorem lie_kAlgebra_eq_complexCartanForm (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} {Y : K} (hY : (Y : L) ∈ R.rootSpace 𝔱 α) (Z : H) :
    ⁅(R.complexCartanInKEquiv h𝔱 Z : K), Y⁆ = R.complexCartanForm α Z • Y := by
  apply Subtype.ext
  change ⁅((R.complexCartanInKEquiv h𝔱 Z : K) : L), (Y : L)⁆ = R.complexCartanForm α Z • (Y : L)
  rw [R.coe_complexCartanInKEquiv]
  exact lie_eq_complexCartanForm R hY Z

/-- A compact root operator shifts a Cartan weight by its root. -/
theorem pow_mem_compactCartanKWeightSpace (h𝔱 : R.IsCompactCartan 𝔱)
    (d : K →ₗ⁅ℂ⁆ Module.End ℂ V) {α ν : 𝔱 →ₗ[ℝ] ℂ} {Y : K}
    (hY : (Y : L) ∈ R.rootSpace 𝔱 α) {x : V} (hx : x ∈ R.compactCartanKWeightSpace h𝔱 d ν)
    (n : ℕ) : (d Y ^ n) x ∈ R.compactCartanKWeightSpace h𝔱 d (ν + n • α) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    apply (R.mem_compactCartanKWeightSpace h𝔱).mpr
    intro X
    let Z : K := R.complexCartanInKEquiv h𝔱 (R.complexCartanOne X)
    have hrel : d Z * d Y - d Y * d Z = α X • d Y := by
      rw [map_lie_eq, R.lie_kAlgebra_eq_complexCartanForm h𝔱 hY, R.complexCartanForm_one, map_smul]
    rw [pow_succ', Module.End.mul_apply]
    change d Z (d Y ((d Y ^ n) x)) = (ν + n.succ • α) X • d Y ((d Y ^ n) x)
    rw [eigen_shift hrel ((R.mem_compactCartanKWeightSpace h𝔱).mp ih X)]
    simp only [succ_nsmul, LinearMap.add_apply, add_assoc]

/-- The normalized coroot as an element of the complex Cartan. -/
def compactCartanCorootElement (α : 𝔱 →ₗ[ℝ] ℂ) : H :=
  let Z := R.corootVector 𝔱 α
  (2 / α Z) • R.complexCartanOne Z

theorem compactCartanForm_corootElement (h𝔱 : R.IsCompactCartan 𝔱)
    {α ν : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) (hν : ∀ X : 𝔱, (ν X).re = 0) :
    R.complexCartanForm ν (R.compactCartanCorootElement α) =
      (R.compactCartanCorootEvaluation α ν : ℂ) := by
  let Z := R.corootVector 𝔱 α
  have ha : α Z = ((α Z).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im,
      (compactCartanRootNegation R 𝔱 h𝔱 α hα).1 Z]
  have hv : ν Z = ((ν Z).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hν Z]
  rw [compactCartanCorootElement, map_smul, R.complexCartanForm_one, smul_eq_mul,
    R.compactCartanCorootEvaluation_apply]
  change (2 / α Z) * ν Z = (((2 / (α Z).im) * (ν Z).im : ℝ) : ℂ)
  rw [div_mul_eq_mul_div, ha, hv, ← mul_assoc, mul_div_mul_right _ _ Complex.I_ne_zero]
  push_cast
  rw [div_mul_eq_mul_div]
  simp [Complex.mul_im]

/-- The root and opposite root of a compact root supply an `sl₂` triple
in the compact Lie algebra. -/
theorem exists_isSl2Triple_kAlgebra (hI : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsCompactRoot 𝔱 α) :
    ∃ (E F : K), (E : L) ∈ R.rootSpace 𝔱 α ∧ (F : L) ∈ R.rootSpace 𝔱 (-α) ∧
      IsSl2Triple (R.complexCartanInKEquiv h𝔱 (R.compactCartanCorootElement α) : K) E F := by
  obtain ⟨E, hE, F, hF, ht⟩ := exists_isSl2Triple_ellipticCartan R hI h𝔱.isEllipticCartan hα.1
  have hneg := (R.isCompactRoot_neg_iff h𝔱 α).mpr hα
  let Z : K := R.complexCartanInKEquiv h𝔱 (R.compactCartanCorootElement α)
  have hZ : (Z : L) = R.normalizedCartanCoroot α := R.coe_complexCartanInKEquiv _ _
  refine ⟨⟨E, hα.2 hE⟩, ⟨F, hneg.2 hF⟩, hE, hF,
    ⟨fun hz => ht.h_ne_zero (hZ ▸ congrArg Subtype.val hz), ?_, ?_, ?_⟩⟩
  · apply Subtype.ext
    change ⁅E, F⁆ = (Z : L)
    rw [hZ]
    exact ht.lie_e_f
  · apply Subtype.ext
    change ⁅(Z : L), E⁆ = 2 • E
    rw [hZ]
    exact ht.lie_h_e_nsmul
  · apply Subtype.ext
    change ⁅(Z : L), F⁆ = -(2 • F)
    rw [hZ]
    exact ht.lie_h_f_nsmul

/-- A vector in a nonzero compact root space has nilpotent adjoint action
in the compact Lie algebra. -/
theorem isNilpotent_ad_kAlgebra_of_mem_rootSpace (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : α ≠ 0) {Y : K} (hY : (Y : L) ∈ R.rootSpace 𝔱 α) :
    IsNilpotent (LieAlgebra.ad ℂ K Y) := by
  let e := R.complexCartanInKEquiv h𝔱
  let χ (Z : R.complexCartanInK h𝔱) := R.complexCartanForm α (e.symm Z)
  let : IsLieAbelian (R.complexCartanInK h𝔱) :=
    (lie_abelian_iff_equiv_lie_abelian e).mp (R.isLieAbelian_complexCartan h𝔱.1)
  have hχ : χ ≠ 0 := by
    intro hz
    apply hα
    ext X
    have h := congrFun hz (e (R.complexCartanOne X))
    simpa only [χ, e.symm_apply_apply, R.complexCartanForm_one, Pi.zero_apply,
      LinearMap.zero_apply] using h
  have hweight : Y ∈ LieModule.weightSpace K χ := by
    apply (LieModule.mem_weightSpace χ Y).mpr
    intro Z
    obtain ⟨Z, rfl⟩ := e.surjective Z
    change ⁅(e Z : K), Y⁆ = R.complexCartanForm α (e.symm (e Z)) • Y
    rw [e.symm_apply_apply]
    exact R.lie_kAlgebra_eq_complexCartanForm h𝔱 hY Z
  exact LieAlgebra.isNilpotent_ad_of_mem_rootSpace (R.complexCartanInK h𝔱) hχ
    (LieModule.weightSpace_le_genWeightSpace K χ hweight)

/-- The bracket of a positive compact root operator distinct from a simple
root with its simple lowering operator is zero or still positive. -/
theorem lie_eq_zero_or_mem_compactPositiveRoot_sub_of_simple (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {α β : 𝔱 →ₗ[ℝ] ℂ}
    (hs : IsSimpleRoot (R.compactPositiveRoots Δ) α) (hβ : β ∈ R.compactPositiveRoots Δ)
    (hne : β ≠ α) {Y F : K} (hY : (Y : L) ∈ R.rootSpace 𝔱 β)
    (hF : (F : L) ∈ R.rootSpace 𝔱 (-α)) :
    ⁅Y, F⁆ = 0 ∨ (β - α) ∈ R.compactPositiveRoots Δ ∧
      ((⁅Y, F⁆ : K) : L) ∈ R.rootSpace 𝔱 (β - α) := by
  by_cases hz : ⁅Y, F⁆ = 0
  · exact Or.inl hz
  right
  have hmem : ((⁅Y, F⁆ : K) : L) ∈ R.rootSpace 𝔱 (β - α) := by
    change ⁅(Y : L), (F : L)⁆ ∈ R.cartanRootSpace 𝔱 (β - α)
    simpa only [sub_eq_add_neg] using R.lie_mem_cartanRootSpace_add hY hF
  have hc := (R.isCompactRoot_iff_mem_kAlgebra_of_rootVector h𝔱 (sub_ne_zero.mpr hne)
    hmem (fun hz' => hz (Subtype.ext hz'))).mpr (⁅Y, F⁆ : K).property
  refine ⟨⟨?_, hc⟩, hmem⟩
  obtain ⟨X₀, hreg, rfl⟩ := hΔ
  refine ⟨hc.1, ?_⟩
  by_contra! h
  have him : ((β - α) X₀).im ≠ 0 := fun hzero =>
    hreg (β - α) hc.1 (Complex.ext ((compactCartanRootNegation R 𝔱 h𝔱 _ hc.1).1 X₀) hzero)
  have hneg : 0 < (-(β - α) X₀).im := by
    simp only [Complex.neg_im]
    exact neg_pos.mpr (lt_of_le_of_ne h him)
  have hcn := (R.isCompactRoot_neg_iff h𝔱 (β - α)).mpr hc
  exact hs.2 β hβ (-(β - α)) ⟨⟨hcn.1, hneg⟩, hcn⟩ (by abel)

end Langlands.RealReductive.RealReductiveGroup
