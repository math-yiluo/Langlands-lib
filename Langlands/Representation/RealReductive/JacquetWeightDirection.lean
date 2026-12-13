import Langlands.Representation.RealReductive.JacquetTranslationChamber
import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter
import Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.CartanRootMultiplicity

/-! # The compact direction corresponding to a split element -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.JacquetTranslation

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra LieModule LieAlgebra
open scoped TensorProduct

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)

local notation "L" => R.complexLieAlgebra

include ht in
private theorem exists_split_eigen {a : P.splitPart} (ha : a ≠ 0) :
    ∃ (x : L) (r : ℝ), x ≠ 0 ∧ r ≠ 0 ∧ ⁅splitElement P a, x⁆ = (r : ℂ) • x := by
  let A : R.lieAlgebra := ⟨a, P.splitPart_le a.2⟩
  have hA : A ∈ R.pSpace := R.mem_pSpace.mpr (P.dagger_eq a a.2)
  have he : ∃ (r : ℝ) (x : R.lieAlgebra), x ≠ 0 ∧ r ≠ 0 ∧ ⁅A, x⁆ = r • x := by
    by_contra hn
    have hz : ad ℝ R.lieAlgebra A = 0 := by
      apply LinearMap.ker_eq_top.mp
      rw [← R.iSup_eigenspace_ad_eq_top hA]
      apply le_antisymm (by rw [R.iSup_eigenspace_ad_eq_top hA]; exact le_top)
      · refine iSup_le fun r x hx => LinearMap.mem_ker.mpr ?_
        have h := Module.End.mem_eigenspace_iff.mp hx
        rw [h]
        exact smul_eq_zero.mpr (or_iff_not_imp_right.mpr fun hne =>
          Classical.byContradiction fun hr => hn ⟨r, x, hne, hr, h⟩)
    have hs : A ∈ R.lieSplitComponent := by
      refine R.mem_lieSplitComponent_iff_commute.mpr ⟨P.dagger_eq a a.2, fun y => ?_⟩
      have h : ⁅A, y⁆ = 0 := LinearMap.congr_fun hz y
      exact sub_eq_zero.mp (congrArg Subtype.val h)
    rw [R.lieSplitComponent_eq_bot_of_isCompactCartan ht, Submodule.mem_bot] at hs
    exact ha (Subtype.ext (congrArg (fun z : R.lieAlgebra => (z : 𝔸)) hs))
  obtain ⟨r, x, hx, hr, he⟩ := he
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] x, r, ?_, hr, ?_⟩
  · intro h
    have hh := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) h
    simp only [R.complexLieAlgebraCoefficient_tmul, map_zero] at hh
    change (1 : ℂ).re • x = 0 at hh
    exact hx (by simpa only [Complex.one_re, one_smul] using hh)
  · change ⁅(1 : ℂ) ⊗ₜ[ℝ] A, (1 : ℂ) ⊗ₜ[ℝ] x⁆ = _
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, he, ← TensorProduct.smul_tmul,
      Complex.real_smul, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem exists_tensor_real_imag {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : ℂ ⊗[ℝ] V) : ∃ b c : V, x = (1 : ℂ) ⊗ₜ[ℝ] b + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] c) := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    refine ⟨z.re • x, z.im • x, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    simpa only [Complex.real_smul, mul_one, smul_eq_mul, mul_comm Complex.I] using
      (Complex.re_add_im z).symm
  | add x y hx hy =>
    obtain ⟨b, c, rfl⟩ := hx
    obtain ⟨d, e, rfl⟩ := hy
    exact ⟨b + d, c + e, by simp only [TensorProduct.tmul_add, smul_add, add_add_add_comm]⟩

private theorem eigen_in_basis {V I : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis I ℂ V) (w : I → ℂ) (A : Module.End ℂ V)
    (hb : ∀ i, A (b i) = w i • b i) {v : V} (hv : v ≠ 0) {r : ℂ} (he : A v = r • v) :
    ∃ i, w i = r := by
  obtain ⟨i, hi⟩ : ∃ i, b.coord i v ≠ 0 := by
    by_contra! h
    exact hv (b.repr.injective (by ext j; rw [map_zero]; exact h j))
  have h : (b.coord i).comp A = w i • b.coord i := by
    apply b.ext
    intro j
    by_cases hj : j = i
    · subst j; simp [hb]
    · simp [hb, Module.Basis.coord_apply, Ne.symm hj]
  have hh := LinearMap.congr_fun h v
  rw [LinearMap.comp_apply, he, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hh
  exact ⟨i, mul_right_cancel₀ hi hh.symm⟩

open private complexCartanEquiv from Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
include ht in
/-- The negative imaginary component of the transported element represents evaluation
of real parts of integral parameters, and is detected by a root. -/
theorem exists_direction [ConnectedSpace G] (X₀ : 𝔱) (hX : R.IsRegularElement 𝔱 X₀)
    {a : P.splitPart} (ha : a ≠ 0) (e : L ≃ₗ⁅ℂ⁆ L) (Z : R.complexCartanSubalgebra 𝔱)
    (hZ : (Z : L) = e (splitElement P a)) :
    ∃ T : 𝔱, (∃ α : 𝔱 →ₗ[ℝ] ℂ, R.IsRoot 𝔱 α ∧ (α T).im < 0) ∧
      ∀ ν : 𝔱 →ₗ[ℝ] ℂ, R.IsAnalyticallyIntegral 𝔱 ν →
        (R.complexCartanForm ν Z).re = (ν T).im := by
  obtain ⟨b, c, hbc⟩ := exists_tensor_real_imag ((complexCartanEquiv R 𝔱).symm Z)
  have hde : Z = R.complexCartanOne b + Complex.I • R.complexCartanOne c := by
    have h := congrArg (complexCartanEquiv R 𝔱) hbc
    rw [LieEquiv.apply_symm_apply, map_add, map_smul] at h
    exact h
  have hre (ν : 𝔱 →ₗ[ℝ] ℂ) (hn : (ν b).re = 0) :
      (R.complexCartanForm ν Z).re = (ν (-c)).im := by
    simp [hde, R.complexCartanForm_one, Complex.mul_re, hn]
  refine ⟨-c, ?_, fun ν hn => hre ν (R.re_eq_zero_of_isAnalyticallyIntegral ht hn b)⟩
  obtain ⟨x, r, hx, hr, h⟩ := exists_split_eigen P ht ha
  have he : ⁅(Z : L), e x⁆ = (r : ℂ) • e x := by rw [hZ, ← LieEquiv.map_lie, h, map_smul]
  obtain ⟨S, α, hw, hb, _⟩ := R.exists_sortedWeightBasis ht X₀ hX
  obtain ⟨i, hi⟩ := eigen_in_basis S.b (fun i => S.w i Z) (ad ℂ L (Z : L))
    (fun i => (mem_weightSpace _ _).mp (S.mem i) Z) (fun hz => hx (e.injective (hz.trans (map_zero e).symm))) he
  rw [hw] at hi
  have har : R.IsRoot 𝔱 (α i) := by
    refine ⟨fun hz => ?_, fun hz => S.b.ne_zero i ?_⟩
    case refine_2 =>
      have hbot : R.cartanRootSpace 𝔱 (α i) = ⊥ := hz
      simpa only [hbot, Submodule.mem_bot] using hb i
    rw [hz] at hi
    apply hr
    simpa [hde, R.complexCartanForm_one] using hi.symm
  obtain ⟨hre0, hn⟩ := compactCartanRootNegation R 𝔱 ht _ har
  have hnz : (α i (-c)).im ≠ 0 := by
    rw [← hre _ (hre0 b), hi, Complex.ofReal_re]; exact hr
  rcases hnz.lt_or_gt with hneg | hpos
  · exact ⟨α i, har, hneg⟩
  · exact ⟨-α i, hn, by simpa using hpos⟩

end Langlands.RealReductive.JacquetTranslation
