import Langlands.Global.AdelicFunctoriality.IntegralTopology
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Algebraic.Integral

/-! # Integral bases of completions of number fields -/

noncomputable section

namespace Langlands.Global.AdelicFunctoriality.FiniteExtension

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField FiniteExtension Langlands.Global.AdelicFunctoriality.IntegralTopology

universe u v

variable {K : Type u} {L : Type v} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] (p : HeightOneSpectrum (𝓞 K)) (q : FinitePlacesAbove L p)

/-- The completion `L_w` of `L` at a finite place `w` above `v` has a `K_v`-basis whose
coordinates characterize the integers: `z ∈ 𝒪_w` exactly when all coordinates of `z` lie in
`𝒪_v`. -/
theorem exists_basis_adicCompletionIntegers :
    ∃ b : Module.Basis (Fin (Module.finrank (p.adicCompletion K) (q.1.adicCompletion L)))
        (p.adicCompletion K) (q.1.adicCompletion L),
      ∀ z : q.1.adicCompletion L, z ∈ q.1.adicCompletionIntegers L ↔
        ∀ i, b.repr z i ∈ p.adicCompletionIntegers K := by
  classical
  let A := p.adicCompletionIntegers K
  let B := q.1.adicCompletionIntegers L
  let Kv := p.adicCompletion K
  let Lw := q.1.adicCompletion L
  have : FiniteDimensional Kv Lw := local_finite p q.1
  have : Module.Free A B := Module.free_of_flat_of_isLocalRing
  let f : B →ₗ[A] Lw := (IsScalarTower.toAlgHom A B Lw).toLinearMap
  have hf : ∀ x : B, f x = (x : Lw) := fun _ => rfl
  have hloc : IsLocalizedModule (nonZeroDivisors A) f :=
    { map_units := fun s => (isLocalizedModule_id (nonZeroDivisors A) Lw Kv).map_units s
      surj := fun z => by
        have hz : IsAlgebraic A z :=
          (IsFractionRing.isAlgebraic_iff A Kv Lw).mpr (Algebra.IsAlgebraic.isAlgebraic z)
        obtain ⟨y, hy, hint⟩ := hz.exists_integral_multiple
        have hB : y • z ∈ B := by
          have h2 : IsIntegral B (y • z) := hint.tower_top
          obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
          rw [← hw]
          exact w.2
        exact ⟨(⟨y • z, hB⟩, ⟨y, mem_nonZeroDivisors_of_ne_zero hy⟩), rfl⟩
      exists_of_eq := fun {x₁ x₂} h => ⟨1, by simpa using Subtype.ext h⟩ }
  let β := Module.Free.chooseBasis A B
  let b₀ := β.ofIsLocalizedModule Kv (nonZeroDivisors A) f
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex A B) = Module.finrank Kv Lw :=
    (Module.finrank_eq_card_basis b₀).symm
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨b₀.reindex e, fun z => ?_⟩
  simp only [Module.Basis.repr_reindex_apply]
  constructor
  · intro hz i
    have h := β.ofIsLocalizedModule_repr_apply Kv (nonZeroDivisors A) f ⟨z, hz⟩ (e.symm i)
    rw [hf] at h
    change b₀.repr z (e.symm i) ∈ A
    rw [h]
    exact (β.repr ⟨z, hz⟩ (e.symm i)).2
  · intro hz
    rw [← b₀.sum_repr z]
    refine Subring.sum_mem (q.1.adicCompletionIntegers L).toSubring fun j _ => ?_
    have hj : b₀.repr z j ∈ A := by simpa using hz (e j)
    rw [Algebra.smul_def, β.ofIsLocalizedModule_apply Kv (nonZeroDivisors A) f, hf]
    exact Subring.mul_mem _ ((completionMap_mem_integers_iff p q.1 _).mpr hj) (β j).2

/-- **Integral bases of completions.** For a finite place `w` of a number field `L` over a
finite place `v` of a number field `K`, the completion `L_w` has a `K_v`-basis whose
coordinates characterize the integers: `z ∈ 𝒪_w` exactly when every coordinate of `z` lies in
`𝒪_v`. -/
def CompletionIntegralBasisStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : FinitePlacesAbove L p),
    ∃ b : Module.Basis (Fin (Module.finrank (p.adicCompletion K) (q.1.adicCompletion L)))
        (p.adicCompletion K) (q.1.adicCompletion L),
      ∀ z : q.1.adicCompletion L, z ∈ q.1.adicCompletionIntegers L ↔
        ∀ i, b.repr z i ∈ p.adicCompletionIntegers K

/-- Proof of `CompletionIntegralBasisStatement` by `exists_basis_adicCompletionIntegers`. -/
theorem completionIntegralBasis : CompletionIntegralBasisStatement.{u, v} :=
  fun _ _ _ _ _ _ _ p q => exists_basis_adicCompletionIntegers p q

end Langlands.Global.AdelicFunctoriality.FiniteExtension
