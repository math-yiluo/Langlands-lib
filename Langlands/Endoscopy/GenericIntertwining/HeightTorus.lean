import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist
import Langlands.Representation.Plancherel.UnramifiedOperatorFamilies
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Topology.Algebra.Group.CompactOpen

/-! # Parametrizing the unramified character group by a height lattice -/

open scoped NNReal

namespace Langlands.Endoscopy.GenericIntertwining

open Plancherel

universe u w t v r

/-- The height parameters cover the unramified character group and pull
back rational operator families to finite entire numerators on open sets. -/
def HeightTorusStatement : Prop :=
  ∀ {M : Type u} [Group M] [TopologicalSpace M]
    {ι : Type w} [Fintype ι] {I : Type t} (H : M →* Multiplicative (ι → ℤ))
    (ν : I → M →* ℝ≥0ˣ) (q : ℝ),
    Continuous H → H.ker = commonNormKernel ν → 1 < q →
    ∃ x : (ι → ℂ) → unramifiedCharacters ν, Continuous x ∧ Function.Surjective x ∧
      (∀ s, (x s).val.toMonoidHom = unramifiedCharacter H q s) ∧
      (∀ s t, x (s + t) = x s * x t) ∧
      (∀ b : unramifiedRegularFunctions ν, AnalyticOnNhd ℂ (fun s => b.val (x s)) Set.univ) ∧
      ∀ (Ω : Set (unramifiedCharacters ν)), IsOpen Ω → Ω.Nonempty →
        IsOpen (x ⁻¹' Ω) ∧ (x ⁻¹' Ω).Nonempty ∧
        ∀ {U : Type v} [AddCommGroup U] [Module ℂ U] {V : Type r} [AddCommGroup V] [Module ℂ V]
          (A : Ω → U →ₗ[ℂ] V), UnramifiedOperatorFamily.IsRationalOperatorOn Ω A →
          ∃ D : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ D Set.univ ∧
            (∀ s, x s ∈ Ω → D s ≠ 0) ∧
            ∀ u : U, ∃ (n : ℕ) (a : Fin n → (ι → ℂ) → ℂ) (v : Fin n → V),
              (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧
              ∀ s (hs : x s ∈ Ω), D s • A ⟨x s, hs⟩ u = ∑ i, a i s • v i

end Langlands.Endoscopy.GenericIntertwining
