import Langlands.Algebra.HarishChandra.HighestWeightCasimir
import Langlands.Representation.RealReductive.CompactCartanCentralCharacter
import Langlands.Representation.RealReductive.CompactCartanWeightPairing
import Langlands.Representation.RealReductive.ComplexTraceCasimir

/-! # The trace Casimir at a compact Cartan parameter -/

noncomputable section

open LieModule Langlands.Algebra.HarishChandra
open scoped TensorProduct

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "H" => R.complexCartanSubalgebra 𝔱

/-- The parameter value of the trace Casimir, with the shift for the chosen positive system. -/
def compactCartanCasimirValue (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (lam : 𝔱 →ₗ[ℝ] ℂ) : ℂ :=
  ((R.rootPairing 𝔱 lam lam - R.rootPairing 𝔱 (rho Δ) (rho Δ) : ℝ) : ℂ)

/-- The half sum of positive compact Cartan roots is imaginary valued. -/
theorem rho_re_eq_zero (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (Z : 𝔱) : (rho Δ Z).re = 0 := by
  let evalRe : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ LinearMap.applyₗ Z
  have h : evalRe (2 • rho Δ) = 0 := by
    rw [← R.sum_positiveRootsFinset_eq_two_rho h𝔱 hΔ, map_sum]
    exact Finset.sum_eq_zero fun α hα =>
      (compactCartanRootNegation R 𝔱 h𝔱 α
        (hΔ.isRoot R 𝔱 ((R.mem_positiveRootsFinset h𝔱 hΔ).mp hα))).1 Z
  rw [map_nsmul, two_nsmul] at h
  change (rho Δ Z).re + (rho Δ Z).re = 0 at h
  linarith

private theorem complexCartanForm_neg_I_one (α : 𝔱 →ₗ[ℝ] ℂ) (Z : 𝔱)
    (h : (α Z).re = 0) :
    R.complexCartanForm α (-Complex.I • R.complexCartanOne Z) = ((α Z).im : ℂ) := by
  apply Complex.ext <;>
    simp [map_smul, R.complexCartanForm_one, Complex.mul_re, Complex.mul_im, h]

/-- The trace Casimir at an imaginary compact Cartan parameter is the squared root-pairing
norm of the parameter minus that of the positive half sum. -/
theorem traceCasimir_value_of_compactCartanParameter (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : ∀ Z, (lam Z).re = 0)
    {χ : R.envelopingCenter → ℂ}
    (hχ : R.IsInfinitesimalCharacterOfParameter 𝔱
      ((fun α => α ∘ₗ R.compactPartInclusion 𝔱) '' Δ) (lam ∘ₗ R.compactPartInclusion 𝔱) 0 χ) :
    χ R.traceCasimir = R.compactCartanCasimirValue Δ lam := by
  classical
  have ⟨X₀, hX₀, hΔX₀⟩ := hΔ
  let X := -Complex.I • R.complexCartanOne X₀
  obtain ⟨S, α, hw, hb, hcover⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  have hpos (i : Fin S.n) : 0 < realWeight S.w X i ↔ α i ∈ Δ :=
    R.sortedWeightBasis_realWeight_pos_iff hΔX₀ S hw hb i
  obtain ⟨-, -, V, _, _, π, v, hv, hkill, hweight, -, hcentral⟩ := hχ
  obtain ⟨hkill', hweight'⟩ := R.highestWeight_of_compactCartanParameter
    h𝔱 S hb (fun i => (hpos i).mp) π v hkill hweight
  let μ := lam - rho Δ
  let ν := R.complexCartanForm μ
  have hμ (Z : 𝔱) : (μ Z).re = 0 := by
    simp [μ, hlam Z, R.rho_re_eq_zero h𝔱 hΔ Z]
  let Zμ := R.corootVector 𝔱 μ
  let Yμ := -Complex.I • R.complexCartanOne Zμ
  have hdual (Y : H) : R.complexTraceForm (Yμ : R.complexLieAlgebra)
      (Y : R.complexLieAlgebra) = ν Y := by
    have he := R.complexCartan_ext
      (f := (R.complexTraceForm (Yμ : R.complexLieAlgebra)).comp
        (R.complexCartanSubalgebra 𝔱).incl.toLinearMap)
      (g := ν) ?_
    · exact LinearMap.congr_fun he Y
    · intro Z
      have hZ : -R.lieAlgebraTraceForm Zμ Z = (μ Z).im := by
        rw [R.lieAlgebraTraceForm_apply]
        exact R.isCorootVector_corootVector 𝔱 (R.exists_isCorootVector h𝔱.2 μ) Z
      change R.complexTraceForm (-Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (Zμ : R.lieAlgebra)))
        ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) = ν (R.complexCartanOne Z)
      rw [map_smul, LinearMap.smul_apply, R.complexTraceForm_tmul, one_mul, Complex.real_smul,
        mul_one, R.complexCartanForm_one]
      apply Complex.ext
      · simp [Complex.mul_re, hμ Z]
      · simpa [Complex.mul_im] using hZ
  let P := R.compactCartanWeightPairing 𝔱 h𝔱
  have hsum : S.positiveWeightSum Yμ = (P (2 • rho Δ) μ : ℂ) := by
    calc
      S.positiveWeightSum Yμ =
          ∑ β ∈ R.positiveRootsFinset h𝔱 hΔ, (P β μ : ℂ) := by
        unfold SortedWeightBasis.positiveWeightSum
        refine Finset.sum_bij (fun i _ => α i) ?_ ?_ ?_ ?_
        · intro i hi
          exact (R.mem_positiveRootsFinset h𝔱 hΔ).mpr ((hpos i).mp (Finset.mem_filter.mp hi).2)
        · intro i hi j _ he
          apply S.line i j
          · intro hz
            exact (Finset.mem_filter.mp hi).2.ne' (by simp [realWeight, hz])
          · rw [hw i, hw j, he]
        · intro β hβ
          have hm := (R.mem_positiveRootsFinset h𝔱 hΔ).mp hβ
          obtain ⟨i, hi⟩ := hcover β (hΔ.isRoot R 𝔱 hm)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpos i).mpr (hi.symm ▸ hm)⟩, hi⟩
        · intro i hi
          have hroot := hΔ.isRoot R 𝔱 ((hpos i).mp (Finset.mem_filter.mp hi).2)
          change S.w i Yμ = (R.compactCartanWeightPairing 𝔱 h𝔱 (α i) μ : ℂ)
          rw [hw i, R.complexCartanForm_neg_I_one _ _
            ((compactCartanRootNegation R 𝔱 h𝔱 _ hroot).1 Zμ),
            R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱]
          rfl
      _ = _ := by
        rw [← R.sum_positiveRootsFinset_eq_two_rho h𝔱 hΔ, map_sum, LinearMap.sum_apply]
        exact (map_sum Complex.ofRealHom _ _).symm
  have hvalue : ν Yμ = (P μ μ : ℂ) := by
    change R.complexCartanForm μ Yμ = (R.compactCartanWeightPairing 𝔱 h𝔱 μ μ : ℂ)
    rw [R.complexCartanForm_neg_I_one _ _ (hμ Zμ), R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱]
    rfl
  have hcas := S.lift_casimir_apply_of_highestWeight R.complexTraceForm
    R.complexTraceForm_nondegenerate R.complexTraceForm_invariant
    ⟨R.complexTraceForm_comm⟩ (R.isLieAbelian_complexCartan h𝔱.1)
    π v ν Yμ hdual hkill' hweight'
  change UniversalEnvelopingAlgebra.lift ℂ π
    (R.traceCasimir : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) v = _ at hcas
  rw [hcentral, hvalue, hsum, ← Complex.ofReal_add] at hcas
  rw [smul_left_injective ℂ hv hcas, compactCartanCasimirValue]
  congr 1
  rw [← R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱,
    ← R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱]
  dsimp only [μ, P]
  simp only [two_nsmul, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 (rho Δ) lam]
  ring

end Langlands.RealReductive.RealReductiveGroup
