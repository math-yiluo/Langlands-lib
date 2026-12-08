import Langlands.Representation.Archimedean.ComplexDominanceStrictLimit

/-! # The block Jacquet functional and coefficient expansions with equal real exponents -/

noncomputable section

open MeasureTheory Matrix
open scoped Matrix ComplexOrder Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.Archimedean.ComplexDominance

open ComplexBlockParabolic ComplexBlockChart ComplexBlockLimit ComplexBlockJacquet ComplexBlockDual
  ComplexBlockFunctional ComplexBlockLimitSum ComplexBlockSlice ComplexPartialJacquet
  ComplexJacquetLimit ComplexGramFormula ComplexDuality Langlands.GeneralLinear ComplexReverseTwist
open ComplexReverseBlockRecursion
  (IsOrthStable coeff blockTerm_translate_eq_of_product blockTerm_translate_eq_sum)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The coefficient of `x` and `y` is a finite sum of coefficients in the inducing family `ψ`
whose primal vectors are orthogonal to nonzero stable spaces. -/
def HasOrthogonalExpansion (n : ℕ) (ψ : ℕ → ℂˣ → ℂ)
    (x y : Langlands.GeneralLinear n ℂ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (α β : ι → Langlands.GeneralLinear n ℂ → ℂ),
    (∀ i, α i ∈ kFiniteFunctions (principalSeries ℂ n (dualChar ψ)) (unitaryCompact ℂ n)) ∧
    (∀ i, β i ∈ kFiniteFunctions (principalSeries ℂ n ψ) (unitaryCompact ℂ n)) ∧
    (∀ i, IsOrthStable n ψ (β i)) ∧
    ∀ g, coeff x y g = ∑ i, coeff (α i) (β i) g

private theorem coeff_smul_left {n : ℕ} (z : ℂ)
    (x y : Langlands.GeneralLinear n ℂ → ℂ) (g : Langlands.GeneralLinear n ℂ) :
    coeff (z • x) y g = z * coeff x y g := by
  simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

private theorem irreducible_blockDual (hirr : TiedIrreducible) {a k : ℕ}
    {χ : ℕ → ℂˣ → ℂ} {e : ℕ → ℂ} {p : ℕ → ℤ}
    (hχ : IsPhasePower χ e) (he : IsBlockDominant e a k)
    (hp : ∀ (l : ℕ) (z : ℂˣ), χ l (phaseUnit z) = ((phaseUnit z : ℂˣ) : ℂ) ^ (p l)) :
    IsIrreducibleGKModule (principalSeriesRep ℂ (k + 1) (blockDualChar a χ))
      (principalSeriesLie ℂ (k + 1) (blockDualChar a χ)) :=
  hirr (k + 1) (blockDualChar a χ)
    (fun l => -(e (a + l)) - ((a : ℕ) : ℂ) / 2) (fun l => -(p (a + l)))
    (isPhasePower_blockDualChar hχ a) (blockDualChar_phase hp a)
    (fun l hl => by
      simp only [Complex.sub_re, Complex.neg_re, add_zero]
      rw [he.tie l (by omega)])

/-- An orthogonal expansion in an inducing family with the same real exponents forces vanishing
of `x(1) · jac ks e p y` on the stable space of left dual vectors. -/
theorem mul_jac_eq_zero_of_expansion (hT1 : ComplexBlockChartIntegrableStatement)
    (hT3 : ComplexBlockParabolicIntegrationStatement) (hirr : TiedIrreducible) :
    ∀ (ks : List ℕ) {χ ψ : ℕ → ℂˣ → ℂ} {e d : ℕ → ℂ} (p q : ℕ → ℤ),
    IsPhasePower χ e → IsPhasePower ψ d →
    (∀ (l : ℕ) (z : ℂˣ), χ l (phaseUnit z) = ((phaseUnit z : ℂˣ) : ℂ) ^ (p l)) →
    (∀ (l : ℕ) (z : ℂˣ), ψ l (phaseUnit z) = ((phaseUnit z : ℂˣ) : ℂ) ^ (q l)) →
    BlockOrdered ks e → BlockOrdered ks d →
    (∀ l < dim ks, (e l).re = (d l).re) →
    ∀ {U : Submodule ℂ (Langlands.GeneralLinear (dim ks) ℂ → ℂ)},
    U ≤ kFiniteFunctions (principalSeries ℂ (dim ks) (dualChar χ)) (unitaryCompact ℂ (dim ks)) →
    (∀ κ ∈ unitaryCompact ℂ (dim ks), ∀ u ∈ U,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (dim ks) ℂ) κ u ∈ U) →
    (∀ (X : Matrix (Fin (dim ks)) (Fin (dim ks)) ℂ), ∀ u ∈ U,
      rightDerivative (matrixModel ℂ (dim ks)) X u ∈ U) →
    ∀ {y : Langlands.GeneralLinear (dim ks) ℂ → ℂ},
    y ∈ kFiniteFunctions (principalSeries ℂ (dim ks) χ) (unitaryCompact ℂ (dim ks)) →
    (∀ x ∈ U, HasOrthogonalExpansion (dim ks) ψ x y) →
    ∀ x ∈ U, x 1 * jac ks e p y = 0
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hexp => by
      intro x hx
      have hsub : ∀ g : Langlands.GeneralLinear (dim []) ℂ, g = 1 := fun g => by
        apply Units.ext
        ext i j
        exact i.elim0
      have hcoeff : ∀ (u v : Langlands.GeneralLinear (dim []) ℂ → ℂ)
          (g : Langlands.GeneralLinear (dim []) ℂ), coeff u v g = u 1 * v 1 := by
        intro u v g
        have hc : (fun κ : unitaryCompact ℂ (dim []) =>
            u ((κ : Langlands.GeneralLinear (dim []) ℂ) * g) * v κ) = fun _ => u 1 * v 1 :=
          funext fun κ => by
            rw [hsub ((κ : Langlands.GeneralLinear (dim []) ℂ) * g),
              hsub (κ : Langlands.GeneralLinear (dim []) ℂ)]
        rw [coeff, hc, integral_const, probReal_univ, one_smul]
      obtain ⟨ι, _, α, β, -, -, hβo, hM⟩ := hexp x hx
      have hβ1 (i : ι) : β i 1 = 0 := by
        obtain ⟨V, -, -, -, hV0, hVorth⟩ := hβo i
        obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
        have hv1 : v 1 ≠ 0 := fun h1 => hv0 (funext fun g => by rw [hsub g]; exact h1)
        have hint := hVorth v hvV
        have hconst : (fun κ : unitaryCompact ℂ (dim []) =>
            v (κ : Langlands.GeneralLinear (dim []) ℂ) * β i κ) = fun _ => v 1 * β i 1 :=
          funext fun κ => by rw [hsub κ]
        rw [hconst, integral_const, probReal_univ, one_smul] at hint
        exact (mul_eq_zero.mp hint).resolve_left hv1
      have h1 := hM 1
      simp only [hcoeff, hβ1, mul_zero, Finset.sum_const_zero] at h1
      exact h1
  | k :: ks, χ, ψ, e, d, p, q, hχ, hψ, hp, hq, ⟨he, hks⟩, ⟨hd, hks'⟩, hEq,
      U, hU, hUK, hUD, y, hy, hexp => by
      let a := dim ks
      by_cases hU0 : U = ⊥
      · intro x hx
        rw [hU0, Submodule.mem_bot] at hx
        subst hx
        simp
      have hφ := blockVector_mem hχ hp a k
      have hTχ : ∀ l : ℕ, l < k + 1 → ∀ z : ℂˣ,
          blockDualChar a χ l z = blockDualChar a χ l z := fun _ _ _ => rfl
      have hTψ : ∀ l : ℕ, l < k + 1 → ∀ z : ℂˣ,
          blockDualChar a ψ l z = blockDualChar a ψ l z := fun _ _ _ => rfl
      have hirrχ := irreducible_blockDual hirr hχ he hp
      have hirrψ := irreducible_blockDual hirr hψ hd hq
      obtain ⟨z, _, hcompare⟩ := exists_blockTerm_eq_mul_sum hT1 hT3 hχ hψ he hd hEq
      obtain ⟨hUM, hUMK, hUMD, -⟩ := map_restrictBlock (k := k) hχ hU hUK hUD hU0
      have hy' := blockPair_mem hT1 hχ he hy hφ.1.1.continuous
      have hexp' : ∀ x' ∈ U.map (restrictBlock (k := k)),
          HasOrthogonalExpansion a (blockShiftChar k ψ) x' (blockPair (blockVector a k e p) y) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨x', hx'U, hx'⟩ := exists_mem_blockDiag_eq hχ hTχ hirrχ hU hUK hUD hx hφ
        obtain ⟨ι, _, α, β, hα, hβ, hβo, hM⟩ := hexp x' hx'U
        choose m P S hPm _ hSm hdec using fun i => exists_blockDiag_decomposition hψ hTψ (hα i)
        refine ⟨Σ i, Fin (m i), inferInstance,
          fun ij => z • restrictBlock (k := k) (P ij.1 ij.2),
          fun ij => blockPair (S ij.1 ij.2) (β ij.1),
          fun ij => Submodule.smul_mem _ z (restrictBlock_mem hψ (hPm ij.1 ij.2)),
          fun ij => blockPair_mem hT1 hψ hd (hβ ij.1) (hSm ij.1 ij.2).1.1.continuous,
          fun ij => ?_, fun g₁ => ?_⟩
        · obtain ⟨V, hV, hVK, hVD, hV0, hVorth⟩ := hβo ij.1
          obtain ⟨hVM, hVMK, hVMD, hVM0⟩ := map_restrictBlock (k := k) hψ hV hVK hVD hV0
          refine ⟨V.map (restrictBlock (k := k)), hVM, hVMK, hVMD, hVM0, ?_⟩
          rintro _ ⟨v, hv, rfl⟩
          exact integral_restrictBlock_mul_blockPair_eq_zero hT1 hT3 hψ hd hTψ hirrψ hV hVK hVD
            (hβ ij.1) hVorth ⟨_, hSm ij.1 ij.2⟩ hv
        · let b := blockDiagGL g₁ (1 : Langlands.GeneralLinear (k + 1) ℂ)
          have hray (s : ℝ) (hs : 0 < s) :
              coeff (n := a + (k + 1)) (fun w => x' (w * b)) y
                (dTail (a := a) (k := k + 1) (positiveUnit s hs)) =
                ∑ i, coeff (n := a + (k + 1)) (fun w => α i (w * b)) (β i)
                  (dTail (a := a) (k := k + 1) (positiveUnit s hs)) := by
            let t := dTail (a := a) (k := k + 1) (positiveUnit s hs)
            have h := hM (t * b)
            change coeff (n := a + (k + 1)) x' y (t * b) =
              ∑ i, coeff (n := a + (k + 1)) (α i) (β i) (t * b) at h
            simpa only [coeff, mul_assoc] using h
          have hlim := hcompare
            (rightTranslation_mem_principalSeries (χ := dualChar χ) (hU hx'U).1 b) hy.1
            (fun i => rightTranslation_mem_principalSeries (χ := dualChar ψ) (hα i).1 b)
            (fun i => (hβ i).1) hray
          have hL := blockTerm_translate_eq_of_product (y := y) g₁ hx'
          have hR := fun i => blockTerm_translate_eq_sum hT1 hψ hd g₁ (hβ i)
            (fun j => (hPm i j).1.1.continuous) (fun j => (hSm i j).1.1.continuous) (hdec i)
          change blockTerm (a := a) (k := k) (fun w => x' (w * b)) y =
            z * ∑ i, blockTerm (a := a) (k := k) (fun w => α i (w * b)) (β i) at hlim
          rw [hL, Finset.sum_congr rfl fun i _ => hR i] at hlim
          simp only [Fintype.sum_sigma, coeff_smul_left]
          refine hlim.trans ?_
          simp only [Finset.mul_sum]
          rfl
      have hEq' (l : ℕ) (hl : l < dim ks) :
          (e l - ((k : ℂ) + 1) / 2).re = (d l - ((k : ℂ) + 1) / 2).re := by
        have hlt : l < dim (k :: ks) := by
          change l < dim ks + (k + 1)
          omega
        rw [Complex.sub_re, Complex.sub_re, hEq l hlt]
      have IH := mul_jac_eq_zero_of_expansion hT1 hT3 hirr ks p q
        (isPhasePower_blockShift (k := k) hχ) (isPhasePower_blockShift (k := k) hψ)
        (blockShiftChar_phase k hp) (blockShiftChar_phase k hq)
        (hks.shift (((k : ℂ) + 1) / 2)) (hks'.shift (((k : ℂ) + 1) / 2)) hEq'
        hUM hUMK hUMD hy' hexp'
      intro x hx
      have h := IH (restrictBlock (k := k) x) ⟨x, hx, rfl⟩
      rw [restrictBlock_apply, blockDiagGL_one_one] at h
      rw [jac_cons]
      exact h

end Langlands.Archimedean.ComplexDominance
