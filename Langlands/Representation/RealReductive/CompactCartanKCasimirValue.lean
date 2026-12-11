import Langlands.Representation.RealReductive.CompactCartanCasimirValue
import Langlands.Representation.RealReductive.CompactCartanKRootBasis
import Langlands.Representation.RealReductive.CompactCartanTensorWeights

/-! # The compact trace Casimir on a highest weight vector -/

noncomputable section

open Langlands.Algebra.HarishChandra
open scoped BigOperators TensorProduct

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "L" => R.complexLieAlgebra
local notation "K" => R.kAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱

/-- The finite set of compact positive roots. -/
def compactPositiveRootsFinset (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    Finset (𝔱 →ₗ[ℝ] ℂ) := by
  classical
  exact (R.positiveRootsFinset h𝔱 hΔ).filter (R.IsCompactRoot 𝔱)

theorem mem_compactPositiveRootsFinset (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {α : 𝔱 →ₗ[ℝ] ℂ} :
    α ∈ R.compactPositiveRootsFinset h𝔱 hΔ ↔ α ∈ R.compactPositiveRoots Δ := by
  simp [compactPositiveRootsFinset, compactPositiveRoots]

theorem sum_compactPositiveRootsFinset_eq_two_rho (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    ∑ β ∈ R.compactPositiveRootsFinset h𝔱 hΔ, β = 2 • rho (R.compactPositiveRoots Δ) := by
  have hfinite : (R.compactPositiveRoots Δ).Finite :=
    (R.compactPositiveRootsFinset h𝔱 hΔ).finite_toSet.subset
      fun _ h => (R.mem_compactPositiveRootsFinset h𝔱 hΔ).mpr h
  have he : hfinite.toFinset = R.compactPositiveRootsFinset h𝔱 hΔ := by
    ext β
    exact (Set.Finite.mem_toFinset _).trans (R.mem_compactPositiveRootsFinset h𝔱 hΔ).symm
  rw [two_nsmul, rho, ← add_smul, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul,
    finsum_mem_eq_finite_toFinset_sum _ hfinite, he]

open private complexCartanForm_neg_I_one from
  Langlands.Representation.RealReductive.CompactCartanCasimirValue

private theorem complexTraceForm_cartanCoroot (h𝔱 : R.IsCompactCartan 𝔱)
    {μ : 𝔱 →ₗ[ℝ] ℂ} (hμ : ∀ Z, (μ Z).re = 0) (Y : H) :
    R.complexTraceForm
      ((-Complex.I • R.complexCartanOne (R.corootVector 𝔱 μ) : H) : L) (Y : L) =
        R.complexCartanForm μ Y := by
  let Zμ := R.corootVector 𝔱 μ
  let Yμ := -Complex.I • R.complexCartanOne Zμ
  have he := R.complexCartan_ext (f := (R.complexTraceForm (Yμ : L)).comp
    (R.complexCartanSubalgebra 𝔱).incl.toLinearMap)
    (g := R.complexCartanForm μ) ?_
  · exact LinearMap.congr_fun he Y
  · intro Z
    have hZ : -R.lieAlgebraTraceForm Zμ Z = (μ Z).im := by
      rw [R.lieAlgebraTraceForm_apply]
      exact R.isCorootVector_corootVector 𝔱 (R.exists_isCorootVector h𝔱.2 μ) Z
    change R.complexTraceForm (-Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (Zμ : R.lieAlgebra)))
      ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) = R.complexCartanForm μ (R.complexCartanOne Z)
    rw [map_smul, LinearMap.smul_apply, R.complexTraceForm_tmul, one_mul, Complex.real_smul,
      mul_one, R.complexCartanForm_one]
    apply Complex.ext
    · simp [Complex.mul_re, hμ Z]
    · simpa [Complex.mul_im] using hZ

/-- The compact Casimir acts on a highest weight vector of imaginary weight `μ`
by the trace pairing of `μ + 2ρ_K` with `μ`. -/
theorem lift_kAlgebraTraceCasimir_apply_of_highestWeight (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {μ : 𝔱 →ₗ[ℝ] ℂ} (hμ : ∀ Z, (μ Z).re = 0)
    {V : Type w} [AddCommGroup V] [Module ℂ V] (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    {x : V} (hx : x ∈ R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) d μ) :
    UniversalEnvelopingAlgebra.lift ℂ (d.comp R.kAlgebra.incl) R.kAlgebraTraceCasimir x =
      (R.rootPairing 𝔱 (μ + 2 • rho (R.compactPositiveRoots Δ)) μ : ℂ) • x := by
  classical
  have ⟨X₀, hX₀, hΔX₀⟩ := hΔ
  let e := R.complexCartanInKEquiv h𝔱
  let X := e (-Complex.I • R.complexCartanOne X₀)
  obtain ⟨S, α, hw, hb, hpos, hcover⟩ := R.exists_sortedWeightBasis_kAlgebra h𝔱 X₀ hX₀ hΔX₀
  obtain ⟨hxw, hxk⟩ := R.mem_compactCartanHighestWeightSpace.mp hx
  let act := LinearMap.applyₗ (R := ℂ) x ∘ₗ d.toLinearMap
  let ν := (R.complexCartanForm μ).comp e.symm.toLinearEquiv.toLinearMap
  have hkill : ∀ y ∈ positiveRootSubmodule (R.complexCartanInK h𝔱) X,
      (d.comp R.kAlgebra.incl) y x = 0 := by
    rw [positiveRootSubmodule_eq_span S.b S.w S.mem]
    have hspan : Submodule.span ℂ (S.b '' {i | 0 < realWeight S.w X i}) ≤
        (act.comp R.kAlgebra.incl.toLinearMap).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact LinearMap.mem_ker.mpr (hxk (α i) ((hpos i).mp hi) _ (hb i))
    exact fun y hy => LinearMap.mem_ker.mp (hspan hy)
  have hweight : ∀ Y : R.complexCartanInK h𝔱,
      (d.comp R.kAlgebra.incl) (Y : K) x = ν Y • x := by
    intro Y
    obtain ⟨Z, rfl⟩ := e.surjective Y
    have he := R.complexCartan_ext (f := act.comp (R.complexCartanSubalgebra 𝔱).incl.toLinearMap)
      (g := (LinearMap.toSpanSingleton ℂ V x).comp (R.complexCartanForm μ)) (fun T => by
        change d (R.complexCartanOne T : L) x = R.complexCartanForm μ (R.complexCartanOne T) • x
        rw [R.coe_complexCartanOne, R.complexCartanForm_one]
        exact R.mem_compactCartanWeightSpace.mp hxw T)
    change d ((e Z : K) : L) x = R.complexCartanForm μ (e.symm (e Z)) • x
    rw [R.coe_complexCartanInKEquiv, e.symm_apply_apply]
    exact LinearMap.congr_fun he Z
  let Zμ := R.corootVector 𝔱 μ
  let Yμ := -Complex.I • R.complexCartanOne Zμ
  let P := R.compactCartanWeightPairing 𝔱 h𝔱
  have hab : IsLieAbelian (R.complexCartanInK h𝔱) :=
    (lie_abelian_iff_equiv_lie_abelian e).mp (R.isLieAbelian_complexCartan h𝔱.1)
  have hdual (Y : R.complexCartanInK h𝔱) :
      R.kAlgebraTraceForm (e Yμ : K) (Y : K) = ν Y := by
    obtain ⟨Z, rfl⟩ := e.surjective Y
    change R.complexTraceForm ((e Yμ : K) : L) ((e Z : K) : L) =
      R.complexCartanForm μ (e.symm (e Z))
    rw [R.coe_complexCartanInKEquiv, R.coe_complexCartanInKEquiv, e.symm_apply_apply]
    exact R.complexTraceForm_cartanCoroot h𝔱 hμ Z
  have heval {β : 𝔱 →ₗ[ℝ] ℂ} (hβ : (β Zμ).re = 0) :
      R.complexCartanForm β Yμ = (P β μ : ℂ) := by
    change R.complexCartanForm β (-Complex.I • R.complexCartanOne Zμ) =
      (R.compactCartanWeightPairing 𝔱 h𝔱 β μ : ℂ)
    rw [complexCartanForm_neg_I_one R β Zμ hβ, R.compactCartanWeightPairing_eq_rootPairing]
    rfl
  have hsum : S.positiveWeightSum (e Yμ) = (P (2 • rho (R.compactPositiveRoots Δ)) μ : ℂ) := by
    calc
      S.positiveWeightSum (e Yμ) =
          ∑ β ∈ R.compactPositiveRootsFinset h𝔱 hΔ, (P β μ : ℂ) := by
        unfold SortedWeightBasis.positiveWeightSum
        refine Finset.sum_bij (fun i _ => α i) ?_ ?_ ?_ ?_
        · intro i hi
          exact (R.mem_compactPositiveRootsFinset h𝔱 hΔ).mpr ((hpos i).mp (Finset.mem_filter.mp hi).2)
        · intro i hi j _ he
          apply S.line i j
          · intro hz
            exact (Finset.mem_filter.mp hi).2.ne' (by simp [realWeight, hz])
          · funext Y
            obtain ⟨Z, rfl⟩ := e.surjective Y
            change S.w i (R.complexCartanInKEquiv h𝔱 Z) = S.w j (R.complexCartanInKEquiv h𝔱 Z)
            rw [hw i Z, hw j Z, he]
        · intro β hβ
          have hm := (R.mem_compactPositiveRootsFinset h𝔱 hΔ).mp hβ
          obtain ⟨i, hi⟩ := hcover β hm
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpos i).mpr (hi.symm ▸ hm)⟩, hi⟩
        · intro i hi
          have hroot := ((hpos i).mp (Finset.mem_filter.mp hi).2).2.1
          change S.w i (R.complexCartanInKEquiv h𝔱 Yμ) = _
          rw [hw i Yμ]
          exact heval ((compactCartanRootNegation R 𝔱 h𝔱 _ hroot).1 Zμ)
      _ = _ := by
        rw [← R.sum_compactPositiveRootsFinset_eq_two_rho h𝔱 hΔ, map_sum, LinearMap.sum_apply]
        exact (map_sum Complex.ofRealHom _ _).symm
  have hvalue : ν (e Yμ) = (P μ μ : ℂ) := by
    change R.complexCartanForm μ (e.symm (e Yμ)) = _
    rw [e.symm_apply_apply]
    exact heval (hμ Zμ)
  have hcas := S.lift_casimir_apply_of_highestWeight R.kAlgebraTraceForm
    R.kAlgebraTraceForm_nondegenerate R.kAlgebraTraceForm_invariant
    ⟨fun U V => R.complexTraceForm_comm (U : L) (V : L)⟩ hab
    (d.comp R.kAlgebra.incl) x ν (e Yμ) hdual hkill hweight
  change UniversalEnvelopingAlgebra.lift ℂ (d.comp R.kAlgebra.incl) R.kAlgebraTraceCasimir x = _ at hcas
  rw [hvalue, hsum, ← Complex.ofReal_add, ← LinearMap.add_apply, ← map_add] at hcas
  simpa only [P, R.compactCartanWeightPairing_eq_rootPairing] using hcas

end Langlands.RealReductive.RealReductiveGroup
