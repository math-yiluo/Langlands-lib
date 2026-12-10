import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.CartanRootCharacterExponential
import Langlands.Representation.RealReductive.CartanZeroReductive
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Root characters of elliptic Cartan subgroups -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}

/-- In the zero group the Cartan subgroup of an elliptic Cartan is compact. -/
theorem compactSpace_cartanSubgroup_of_isEllipticCartan (hI : R.IsInnerType)
    (hh : R.IsEllipticCartan h) : CompactSpace (R.cartanSubgroup h) := by
  have : Subsingleton (R.cartanSplitSubspace h) := by
    refine ⟨fun X Y => Subtype.ext ?_⟩
    have vanishes (Z : R.cartanSplitSubspace h) : Z.val = 0 := by
      apply R.eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup hI
      · rw [R.lieSplitComponent_eq_cartan_inf_pSpace hh]
        exact ⟨Z.property.1, Z.property.2.1⟩
      · exact Z.property.2.2
    rw [vanishes X, vanishes Y]
  let : CompactSpace (R.cartanCompactPart h) :=
    isCompact_iff_compactSpace.mp (R.isCompact_cartanCompactPart h)
  obtain ⟨e, _⟩ := R.exists_cartanSubgroupPolar hh.1
  exact e.surjective.compactSpace e.continuous

/-- Root characters of a compact Cartan subgroup have modulus one. -/
theorem norm_cartanRootCharacter_eq_one [CompactSpace (R.cartanSubgroup h)]
    (α : h →ₗ[ℝ] ℂ) (b : R.cartanSubgroup h) : ‖(R.cartanRootCharacter h α b : ℂ)‖ = 1 := by
  let ξ := R.cartanRootCharacter h α
  let f (z : R.cartanSubgroup h) := ‖(ξ z : ℂ)‖
  have hf : Continuous f := (Units.continuous_val.comp (R.continuous_cartanRootCharacter h α)).norm
  obtain ⟨B, hB⟩ := (isCompact_range hf).bddAbove
  have hLe (z : R.cartanSubgroup h) : f z ≤ 1 := by
    by_contra! hz
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B hz
    have hBound : f (z ^ m) ≤ B := hB ⟨z ^ m, rfl⟩
    simp only [f, map_pow, Units.val_pow_eq_pow_val, norm_pow] at hBound
    exact (not_lt_of_ge hBound) hm
  have hInv := hLe b⁻¹
  simp only [f, map_inv, Units.val_inv_eq_inv_val, norm_inv] at hInv
  exact le_antisymm (hLe b) ((inv_le_one₀ (norm_pos_iff.mpr (ξ b).ne_zero)).mp hInv)

/-- Every root of an elliptic Cartan is purely imaginary on the real Cartan Lie algebra. -/
theorem isImaginaryCartanRoot_of_isEllipticCartan_of_innerType (hR : R.IsConnectedRealPoints)
    (hI : R.IsInnerType) (hh : R.IsEllipticCartan h) {α : h →ₗ[ℝ] ℂ}
    (hα : R.IsCartanRoot h α) : R.IsImaginaryCartanRoot h α := by
  let := R.compactSpace_cartanSubgroup_of_isEllipticCartan hI hh
  refine ⟨hα, fun Z => ?_⟩
  obtain ⟨S, hS, hZS⟩ := R.exists_sub_mem_lieZeroGroup hI Z
  have hSh : S ∈ h := by
    rw [R.lieSplitComponent_eq_cartan_inf_pSpace hh] at hS
    exact hS.1
  let T : h := Z - ⟨S, hSh⟩
  have hT : (T : R.lieAlgebra) ∈ R.lieZeroGroup := hZS
  rw [← R.range_zeroLieAlgebraInclusion] at hT
  obtain ⟨U, hU⟩ := hT
  let Y : R.cartanZeroLieAlgebra h :=
    ⟨R.cartanInclusion h T, ⟨⟨T, rfl⟩, by
      change ((T : R.lieAlgebra) : A) ∈ R.zeroGroupLieAlgebra
      rw [← hU]
      exact U.property⟩⟩
  have he : R.cartanZeroToCartan h Y = T :=
    (LinearEquiv.ofInjective (R.cartanInclusion h) (R.cartanInclusion_injective h)).symm_apply_apply _
  have hs : α ⟨S, hSh⟩ = 0 :=
    R.root_apply_eq_zero_of_mem_center hα ⟨S, hSh⟩ (R.mem_lieSplitComponent.mp hS).2
  have hαT : α T = α Z := by
    change α (Z - ⟨S, hSh⟩) = α Z
    rw [map_sub, hs, sub_zero]
  have hnorm := congrArg norm (R.cartanRootCharacter_cartanZeroExp hR hh.1 hα Y)
  rw [R.norm_cartanRootCharacter_eq_one, Complex.norm_exp, he, hαT] at hnorm
  exact Real.exp_injective (hnorm.symm.trans Real.exp_zero.symm)

/-- The root character gives the scalar action on a one-dimensional root space. -/
theorem complexAdjoint_eq_smul_of_mem_cartanRootSpace (hh : R.IsThetaStableCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) (b : R.cartanSubgroup h)
    {E : R.complexLieAlgebra} (hE : E ∈ R.cartanRootSpace h α) :
    R.complexAdjoint ((b : R.zeroGroup) : G) E = (R.cartanRootCharacter h α b : ℂ) • E := by
  obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one
    (R.finrank_cartanRootSpace_eq_one hh hα) (R.cartanRootAction h α b)
  have hξ : (R.cartanRootCharacter h α b : ℂ) = c := by
    change LinearMap.det (R.cartanRootAction h α b) = c
    rw [hc, LinearMap.det_smul, R.finrank_cartanRootSpace_eq_one hh hα, pow_one,
      LinearMap.det_id, mul_one]
  rw [hξ]
  exact congrArg Subtype.val (LinearMap.congr_fun hc ⟨E, hE⟩)

/-- A vector on the coroot line whose root exponential realizes the phase of a Cartan point. -/
def cartanRootPhase (hh : R.IsCartanSubalgebra h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) (b : R.cartanSubgroup h) :
    R.cartanZeroLieAlgebra h :=
  (Complex.arg (R.cartanRootCharacter h α b : ℂ) / R.rootPairing h α α) •
    R.corootVectorInCartanZeroLieAlgebra hh hα

/-- On an elliptic Cartan the root character of a Cartan point is attained on the coroot line. -/
theorem cartanRootCharacter_cartanRootPhase (hR : R.IsConnectedRealPoints)
    (hI : R.IsInnerType) (hh : R.IsEllipticCartan h) {α : h →ₗ[ℝ] ℂ}
    (hα : R.IsCartanRoot h α) (ha : R.rootPairing h α α ≠ 0) (b : R.cartanSubgroup h) :
    R.cartanRootCharacter h α (R.cartanZeroExpToSubgroup hR hh.1.1 (R.cartanRootPhase hh.1.1 hα b)) =
      R.cartanRootCharacter h α b := by
  let := R.compactSpace_cartanSubgroup_of_isEllipticCartan hI hh
  let H := R.corootVector h α
  let z : ℂ := R.cartanRootCharacter h α b
  have hH : (α H).re = 0 := (R.isImaginaryCartanRoot_of_isEllipticCartan_of_innerType hR hI hh hα).2 H
  have hCartan : R.IsCartanSubalgebra h := hh.1.1
  have hRoot : R.IsRoot h α := hα
  have hExp :
      α (R.cartanZeroToCartan h (R.cartanRootPhase hh.1.1 hα b)) = (Complex.arg z : ℂ) * Complex.I := by
    change α (R.cartanZeroToCartan h
      ((Complex.arg z / R.rootPairing h α α) • R.corootVectorInCartanZeroLieAlgebra hCartan hRoot)) = _
    rw [map_smul, R.cartanZeroToCartan_corootVectorInCartanZeroLieAlgebra hCartan hRoot, map_smul]
    change ((Complex.arg z / (α H).im) : ℝ) • α H = (Complex.arg z : ℂ) * Complex.I
    rw [Complex.real_smul]
    apply Complex.ext
    · simp [Complex.mul_re, hH]
    · have ha' : (α H).im ≠ 0 := ha
      simpa [Complex.mul_im] using div_mul_cancel₀ (Complex.arg z) ha'
  apply Units.ext
  rw [R.cartanRootCharacter_cartanZeroExp hR hh.1 hα, hExp]
  have hz := Complex.norm_mul_exp_arg_mul_I z
  rw [show ‖z‖ = 1 from R.norm_cartanRootCharacter_eq_one α b, Complex.ofReal_one, one_mul] at hz
  exact hz

end Langlands.RealReductive.RealReductiveGroup
