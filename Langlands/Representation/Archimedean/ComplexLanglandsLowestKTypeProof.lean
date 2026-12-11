import Langlands.Representation.Archimedean.LowestKTypeChain
import Langlands.Representation.Archimedean.LowestKTypeWeights
import Langlands.Representation.Archimedean.ComplexReverseIntertwinerTied
import Langlands.Representation.Archimedean.ComplexTemperedStandardIrreducibleProof
import Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleReduction

/-!
# Proof that the lowest `U(n)`-type survives in the Langlands quotient

`Langlands.Archimedean.complexLanglandsLowestKType` proves
`ComplexLanglandsLowestKTypeStatement`.
-/

noncomputable section

open scoped Manifold ContDiff Matrix Matrix.Norms.Operator TensorProduct

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean

open Langlands.LocalFactor.Archimedean LowestKType ComplexPermutation ComplexLowestKType
open ComplexMinorProduct

universe u

/-- **The lowest `U(n)`-type of a Langlands quotient.** -/
theorem complexLanglandsLowestKType : ComplexLanglandsLowestKTypeStatement.{u} := by
  intro n V _ _ ρ π _hgk _hirr d hord A hA0 hA τ hτ
  classical
  -- the Langlands order on positions
  have hord' : ∀ p q : Fin n, p ≤ q → (d q).exponent.re ≤ (d p).exponent.re := by
    intro p q hpq
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_ofFn.mp hord) hlt
  -- the sorting permutation and the minor weights
  set σ₀ := Tuple.sort (fun k => (d k).weight) with hσ₀
  obtain ⟨c, e, hce⟩ := exists_minorWeight _ (Tuple.monotone_sort (fun k => (d k).weight))
  have hw : ∀ k, (d (σ₀ k)).weight = minorWeight c e k := fun k => (hce k).symm
  -- the lowest `U(n)`-type vector
  obtain ⟨f₀, hf₀, hhw⟩ := exists_lowestVector d σ₀ c e hw
  -- an intertwiner to the reversed standard module that does not vanish on it
  have hf₀' : IsLowestVector (List.ofFn (d ∘ ⇑(1 : Equiv.Perm (Fin n))))
      ((1 : Equiv.Perm (Fin n)).symm * σ₀) c e f₀ := by
    rw [show (1 : Equiv.Perm (Fin n)).symm * σ₀ = σ₀ by
      rw [show (1 : Equiv.Perm (Fin n)).symm = 1 from rfl, one_mul]]
    exact hf₀
  obtain ⟨T, hT, hTf⟩ := reach_revPerm (d := d) (σ₀ := σ₀) (c := c) (e := e) hord' hw 1 f₀ hf₀'
  have key : ∀ Lr : List ComplexCharacterData, List.ofFn (d ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin n)))
      = Lr → ∃ T' : KF n (List.ofFn d) →ₗ[ℂ] KF n Lr,
        IsComplexStandardIntertwining n (complexStandardRep n Lr) (complexStandardLie n Lr)
          (List.ofFn d) T' ∧ T' f₀ ≠ 0 := by
    intro Lr hLr
    subst hLr
    exact ⟨T, hT, hTf⟩
  obtain ⟨T', hT', hT'f⟩ := key _ (ofFn_comp_revPerm d)
  -- the kernel of `A` is a proper submodule, hence killed by `T'`
  have hsub : IsGKSubmodule (complexStandardRep n (List.ofFn d))
      (complexStandardLie n (List.ofFn d)) (LinearMap.ker A) :=
    isGKSubmodule_ker_of_intertwine (fun k f => hA.map_rep k f) (fun Y f => hA.map_lie Y f)
  have htop : LinearMap.ker A ≠ ⊤ := fun h => hA0 (LinearMap.ker_eq_top.mp h)
  have hker := complexReverseIntertwinerKernelReduction complexTemperedStandardIrreducible n
    (List.ofFn d) T' (LinearMap.ker A) (List.length_ofFn) hord hT' hsub htop
  have hAf : A f₀ ≠ 0 := fun h => hT'f (hker (LinearMap.mem_ker.mpr h))
  -- the highest weight
  have hηeq : (fun p => ((rightWt c e p : ℤ) : ℂ)) = fun p => ((d (τ p)).weight : ℂ) := by
    have hanti : Antitone ((fun k => (d k).weight) ∘
        ⇑(σ₀ * (Fin.revPerm : Equiv.Perm (Fin n)))) := by
      intro p q hpq
      simp only [Function.comp_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply, hw]
      exact minorWeight_mono c e (Fin.rev_le_rev.mpr hpq)
    have huniq := Tuple.unique_antitone hanti hτ
    funext p
    have := congrFun huniq p
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply, hw] at this
    rw [rightWt_eq_minorWeight_rev, this]
  have hcca : ∀ (Z : Matrix (Fin n) (Fin n) ℂ) (f : KF n (List.ofFn d)),
      A (complexCompactAction (complexStandardLie n (List.ofFn d)) Z f) =
        complexCompactAction π Z (A f) := fun Z f => hA.map_lie _ f
  refine ⟨A f₀, ?_⟩
  rw [← hηeq]
  refine ⟨hAf, fun p q hpq => ?_, fun p => ?_⟩
  · rw [← hcca, hhw.2.1 p q hpq, map_zero]
  · rw [← hcca, hhw.2.2 p, map_smul]

end Langlands.Archimedean
