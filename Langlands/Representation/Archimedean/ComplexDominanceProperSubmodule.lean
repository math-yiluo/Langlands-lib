import Langlands.Representation.Archimedean.ComplexDominanceStrict
import Langlands.Representation.Archimedean.ComplexDominanceWeak
import Langlands.Representation.Archimedean.ComplexTemperedStandardIrreducibleProof

/-! # Strict exponent dominance for a proper stable submodule -/

noncomputable section

open Matrix
open scoped Matrix TensorProduct Matrix.Norms.Operator

namespace Langlands.Archimedean.ComplexDominance

open Langlands.LocalFactor.Archimedean ComplexBlockJacquet ComplexBlockFunctional
  ComplexBlockNonvanishing ComplexBlockParabolic ComplexDuality ComplexGramFormula
  ComplexPartialJacquet ComplexPermutation ComplexStandardHomTransposeProof ComplexStrictLanglandsQuotient
  ComplexTemperedIrreducible RealLanglandsDominance
open ComplexReverseBlockRecursion (IsOrthStable)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem blockOrdered_of_real_eq :
    ∀ {ks : List ℕ} {e d : ℕ → ℂ}, BlockOrdered ks e →
      (∀ l < dim ks, (e l).re = (d l).re) → BlockOrdered ks d
  | [], _, _, _, _ => trivial
  | k :: ks, e, d, ⟨he, hks⟩, hEq => by
    change (∀ l < dim ks + (k + 1), (e l).re = (d l).re) at hEq
    refine ⟨⟨?_, ?_, ?_⟩, blockOrdered_of_real_eq hks (fun l hl => hEq l (by omega))⟩
    · intro j hj
      rw [← hEq (dim ks + j) (by omega), ← hEq (dim ks) (by omega)]
      exact he.tie j hj
    · intro l hl
      rw [← hEq (l + 1) (by omega), ← hEq l (by omega)]
      exact he.ord l hl
    · intro l hl
      rw [← hEq (l + 1) (by omega), ← hEq l (by omega)]
      exact he.gap l hl

variable {n : ℕ} {ds es : List ComplexCharacterData}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- A subquotient of a proper stable submodule of a standard module has a strict prefix
inequality, provided all the weak prefix inequalities hold. -/
theorem exists_prefix_lt {W : Submodule ℂ (KF n ds)}
    (hes : es.length = n) (hE : IsComplexLanglandsOrdered es)
    (hirr : IsIrreducibleGKModule ρ π)
    (hW : IsGKSubmodule (complexStandardRep n ds) (complexStandardLie n ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : KF n es →ₗ[ℂ] V} (hp : IsComplexStandardIntertwining n ρ π es p) (hp0 : p ≠ 0)
    (hWtop : W ≠ ⊤)
    (hle : ∀ l : ℕ, ((es.map fun d => d.exponent.re).take l).sum ≤
      ((ds.map fun d => d.exponent.re).take l).sum) :
    ∃ l : ℕ, ((es.map fun d => d.exponent.re).take l).sum <
      ((ds.map fun d => d.exponent.re).take l).sum := by
  by_contra! hstrict
  have hEq : ∀ l < n, (complexPositionExponent es l).re = (complexPositionExponent ds l).re := by
    apply eq_of_prefix_eq
    intro l _
    simpa only [sum_take_exponent] using le_antisymm (hle l) (hstrict l)
  let e := complexPositionExponent es
  let d := complexPositionExponent ds
  obtain ⟨ks, hn, hks⟩ := ComplexBlockLanglandsQuotient.exists_blockOrdered n e
    (fun l hl => ComplexBlockLanglandsQuotient.exponent_ordered hE l (hes.symm ▸ hl))
  subst hn
  have hks' : BlockOrdered ks d := blockOrdered_of_real_eq hks hEq
  let χ := complexPositionCharacter es
  let ψ := complexPositionCharacter ds
  have hχ : IsPhasePower χ e := ComplexStrictLanglandsQuotient.isPhasePower es
  have hψ : IsPhasePower ψ d := ComplexStrictLanglandsQuotient.isPhasePower ds
  have hphase := complexPositionCharacter_phase es
  have hT1 := complexBlockChartIntegrable
  obtain ⟨b, L, _, hJac⟩ := exists_jac_testVector_ne_zero hT1 ks
    (complexPositionWeight es) hχ hphase hks
  let y : KF (dim ks) es :=
    ⟨testVector (dim ks) e (complexPositionWeight es) b L, testVector_mem hχ hphase b L⟩
  obtain ⟨w, hw⟩ := hq.1 (p y)
  have hWorth : IsOrthStable (dim ks) ψ (w : KF (dim ks) ds).val := by
    let R := functionSubspace W
    refine ⟨ComplexJacquetKernel.annihilator ψ R (functionSubspace_le W),
      ComplexJacquetKernel.annihilator_le R (functionSubspace_le W),
      ComplexJacquetKernel.annihilator_rightTranslation R
        (functionSubspace_le W) (functionSubspace_rightTranslation hW),
      ComplexJacquetKernel.annihilator_rightDerivative hψ R
        (functionSubspace_le W) (functionSubspace_rightDerivative hW),
      annihilator_functionSubspace_ne_bot hW hWtop, ?_⟩
    intro v hv
    exact hv.2 _ ⟨(w : KF (dim ks) ds), w.2, rfl⟩
  have hpS := surjective_of_isComplexStandardIntertwining (dim ks) hirr hp hp0
  have hker := ker_stable hp
  let P := functionSubspace (LinearMap.ker p)
  let U := ComplexJacquetKernel.annihilator χ P (functionSubspace_le (LinearMap.ker p))
  have hU := ComplexJacquetKernel.annihilator_le P (functionSubspace_le (LinearMap.ker p))
  have hUK := ComplexJacquetKernel.annihilator_rightTranslation P
    (functionSubspace_le (LinearMap.ker p)) (functionSubspace_rightTranslation hker)
  have hUD := ComplexJacquetKernel.annihilator_rightDerivative hχ P
    (functionSubspace_le (LinearMap.ker p)) (functionSubspace_rightDerivative hker)
  have hU0 : U ≠ ⊥ := annihilator_functionSubspace_ne_bot hker (ker_ne_top hp0)
  have hexp : ∀ x ∈ U, HasOrthogonalExpansion (dim ks) ψ x y.val := by
    intro x hx
    let u : DualSpace (dim ks) es := ⟨x, hx.1⟩
    have hAnn (t : KF (dim ks) es) (ht : t ∈ LinearMap.ker p) : pairing es u t = 0 :=
      hx.2 t.val ⟨t, ht, rfl⟩
    obtain ⟨v, hTransfer⟩ := exists_transfer hW hq hp hpS u hAnn
    refine ⟨Unit, inferInstance, fun _ => v.val, fun _ => (w : KF (dim ks) ds).val,
      fun _ => v.2, fun _ => (w : KF (dim ks) ds).2, fun _ => hWorth, ?_⟩
    intro g
    simpa only [Fintype.sum_unique] using (hTransfer w y hw g).symm
  obtain ⟨x, hx, hx1⟩ := exists_mem_apply_one_ne_zero hU hUK hU0
  have h0 := mul_jac_eq_zero_of_expansion hT1 complexBlockParabolicIntegration
    (ComplexBlockLanglandsQuotient.tiedIrreducible complexTemperedStandardIrreducible)
    ks (complexPositionWeight es) (complexPositionWeight ds) hχ hψ hphase
    (complexPositionCharacter_phase ds) hks hks' hEq hU hUK hUD y.2 hexp x hx
  exact (mul_ne_zero hx1 hJac) h0

end Langlands.Archimedean.ComplexDominance
