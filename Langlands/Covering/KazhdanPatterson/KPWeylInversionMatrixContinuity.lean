import Langlands.Covering.GenuineBorelConstantTerm

/-! # Continuity of the Weyl inversion matrix

The matrix `weylInversionMatrix w Y` supported on the inversions of `w⁻¹` depends continuously on
its coordinates `Y`, and so does its lift `borelUnipotentLift U (weylInversionMatrix w Y)` through
a unipotent lift family `U` with values in a topological group.
-/

universe u v

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic

variable {r : ℕ}

/-- The matrix with entries `Y` at the inversions of `w⁻¹` and `0` elsewhere depends continuously
on `Y`. -/
theorem continuous_weylInversionMatrix {R : Type*} [Zero R] [TopologicalSpace R]
    (w : Equiv.Perm (Fin r)) :
    Continuous fun Y : permutationInversions r w⁻¹ → R => weylInversionMatrix w Y := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun Y : permutationInversions r w⁻¹ → R =>
    if h : (i, j) ∈ permutationInversions r w⁻¹ then Y ⟨(i, j), h⟩ else 0
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

section BorelUnipotentLift

open Langlands.Global

variable {K : Type u} [Field K] [NumberField K]

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

/-- The lift `ñ(Y) = borelUnipotentLift U (weylInversionMatrix w Y)` of the element of `N_w(𝔸_K)`
with coordinates `Y` depends continuously on `Y`. -/
theorem continuous_borelUnipotentLift_weylInversionMatrix (w : Equiv.Perm (Fin r)) :
    Continuous fun Y : permutationInversions r w⁻¹ → Adeles K =>
      borelUnipotentLift U (weylInversionMatrix w Y) := by
  have hcol (j : Fin r) :
      Continuous fun X : Matrix (Fin r) (Fin r) (Adeles K) => borelColumnLift U X j := by
    refine (U.continuous_lift _).comp (continuous_ofAdd.comp ?_)
    refine continuous_pi fun a => continuous_pi fun b => ?_
    change Continuous fun X : Matrix (Fin r) (Fin r) (Adeles K) =>
      if (b : ℕ) = 0 then X (Fin.castLE j.isLt.le a) j else 0
    split_ifs
    · exact (continuous_apply j).comp (continuous_apply _)
    · exact continuous_const
  simp only [borelUnipotentLift, List.ofFn_eq_map]
  exact continuous_list_prod _ fun j _ => (hcol j.rev).comp (continuous_weylInversionMatrix w)

end BorelUnipotentLift

end Langlands.KazhdanPatterson
