import Langlands.Representation.Archimedean.ComplexJacquetFrobeniusProof
import Langlands.Representation.Archimedean.ComplexPermutationSwap

/-!
# Frobenius reciprocity with the value at the identity

The Library's `complexJacquetFrobenius` turns a nonzero Jacquet functional `ℓ` on a
`(𝔤𝔩_n(ℂ), U(n))`-module into a nonzero embedding into a complex standard module. Its map is
`w ↦ f_w` with `f_w(1) = ℓ(w)`. This module records that value, and its consequence for
standard modules: a Jacquet functional `ℓ` on `X(ds)` with the exponents of `es` gives an
intertwining map `S : X(ds) → X(es)` with `(S v)(1) = ℓ(v)`.
-/

noncomputable section

open scoped TensorProduct Matrix Matrix.Norms.Operator ContDiff Topology Manifold

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean.LowestKType

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean ComplexPermutation

variable {n : ℕ}

/-- **Frobenius reciprocity with value.** -/
theorem frobenius_with_value {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hgk : IsComplexGKModule n ρ π) (ℓ : V →ₗ[ℂ] ℂ) (a b : Fin n → ℂ) (hℓ : ℓ ≠ 0)
    (hJ : IsComplexJacquetFunctional n π ℓ a b) :
    ∃ d : Fin n → ComplexCharacterData,
      (∀ j : Fin n, 2 * (d j).exponent + ((n : ℂ) - 1) - 2 * ((j : ℕ) : ℂ) = a j) ∧
      (∀ j : Fin n, Complex.I * ((d j).weight : ℂ) = b j) ∧
      ∃ B : V →ₗ[ℂ] kFiniteFunctions (complexStandardModule n (List.ofFn d))
          (unitaryCompact ℂ n),
        IsComplexStandardEmbedding n ρ π (List.ofFn d) B ∧
          ∀ w, (B w : Langlands.GeneralLinear n ℂ → ℂ) 1 = ℓ w := by
  obtain ⟨l, hl, hT⟩ := hJ.exists_weight hgk hℓ
  set d : Fin n → ComplexCharacterData := fun j =>
    characterOfParams (l j) ((a j - ((n : ℂ) - 1) + 2 * ((j : ℕ) : ℂ)) / 2) with hd
  have hda : ∀ j : Fin n, 2 * (d j).exponent + ((n : ℂ) - 1) - 2 * ((j : ℕ) : ℂ) = a j := by
    intro j
    simp only [hd, characterOfParams_exponent]
    ring
  have hdl : ∀ j : Fin n, (d j).weight = l j := fun j => by simp [hd]
  refine ⟨d, hda, fun j => by rw [hdl, hl j], ?_⟩
  have hmem : ∀ w : V, frobeniusFunction ρ ℓ l a w ∈
      kFiniteFunctions (complexStandardModule n (List.ofFn d)) (unitaryCompact ℂ n) := by
    intro w
    refine ⟨⟨contMDiff_frobeniusFunction hgk hT a w, fun a' u g => ?_⟩,
      frobeniusFunction_mem_kFiniteVectors hT a w (hgk.1 w)⟩
    rw [frobeniusFunction_diagonal_mul hT a w a' u g, principalSeriesCharacter_ofFn]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [hdl, hda]
  let B : V →ₗ[ℂ] kFiniteFunctions (complexStandardModule n (List.ofFn d))
      (unitaryCompact ℂ n) :=
    { toFun := fun w => ⟨frobeniusFunction ρ ℓ l a w, hmem w⟩
      map_add' := fun w w' => Subtype.ext (frobeniusFunction_add a w w')
      map_smul' := fun c w => Subtype.ext (frobeniusFunction_smul a c w) }
  have hB : ∀ w, (B w : Langlands.GeneralLinear n ℂ → ℂ) = frobeniusFunction ρ ℓ l a w :=
    fun _ => rfl
  refine ⟨B, ⟨fun k v => ?_, fun X v => ?_⟩, fun w => ?_⟩
  · rw [hB, hB]
    funext g
    exact (frobeniusFunction_mul_unitary hT a v g k _ rfl).symm
  · rw [hB, hB]
    funext g
    exact (rightDerivative_frobeniusFunction hgk hJ hT v X g).symm
  · rw [hB]
    have h2 := frobeniusFunction_eq hT a w 1 1 Matrix.blockTriangular_one isUnit_one (by simp)
    rw [borelChar_one, one_mul, map_one, Module.End.one_apply] at h2
    exact h2

/-- **Intertwining maps between standard modules from Jacquet functionals, with value.** -/
theorem exists_intertwining_of_jacquet (ds es : List ComplexCharacterData) (hes : es.length = n)
    (ℓ : (KF n ds) →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0)
    (hJ : IsComplexJacquetFunctional n (complexStandardLie n ds) ℓ (listExponent n es hes)
      (listWeight n es hes)) :
    ∃ S : (KF n ds) →ₗ[ℂ] (KF n es),
      IsComplexStandardIntertwining n (complexStandardRep n es) (complexStandardLie n es) ds S ∧
        ∀ v, (S v : Langlands.GeneralLinear n ℂ → ℂ) 1 = ℓ v := by
  obtain ⟨dd, hda, hdb, B, hB, hBv⟩ := frobenius_with_value
    (isComplexGKModule_complexStandardModule n ds) ℓ _ _ hℓ hJ
  have hparams : ∀ j : Fin n, dd j = es.get (Fin.cast hes.symm j) := by
    intro j
    apply eq_of_params
    · have h := hdb j
      rw [listWeight] at h
      have h' : ((dd j).weight : ℂ) = ((es.get (Fin.cast hes.symm j)).weight : ℂ) :=
        mul_left_cancel₀ Complex.I_ne_zero h
      exact_mod_cast h'
    · have h := hda j
      rw [listExponent] at h
      have h' : 2 * (dd j).exponent = 2 * (es.get (Fin.cast hes.symm j)).exponent := by
        linear_combination h
      exact mul_left_cancel₀ two_ne_zero h'
  have hlist : List.ofFn dd = es := by
    rw [← ofFn_get_eq es hes]
    congr 1
    funext j
    exact hparams j
  subst hlist
  exact ⟨B, intertwining_of_embedding hB, hBv⟩

end Langlands.Archimedean.LowestKType
