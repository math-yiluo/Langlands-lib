# Proof of independence of orbital functionals on distinct classes

Module `Langlands.Stabilization.Local.WeightedReal.OrbitalIndependenceProof`
proves `OrbitalIndependenceStatement` from
`Langlands.Stabilization.Local.WeightedReal.OrbitalIndependence` as the
theorem `orbitalIndependence`.

## Facts about classes

For a twisted space `B : TwistedSpace M X` and a subgroup `H`:

- `SimultaneousTransfer.TwistedSpace.conj_one` in `OrbitProperCriterion`: `B.conj 1 q = q`.
- `isConjugate_equivalence`: conjugacy by `H` is an equivalence relation
  (`B.conj_mul` for transitivity, inverses for symmetry).
- `continuous_twistedSpace_conj`: if `B.IsTopological`, each `B.conj y` is
  continuous, as a composite of the continuous left and right actions.
- `conj_mem_closure_isConjugate`: the closure of a class is stable under
  conjugation by `H`, because `B.conj y` is continuous and maps the class
  into itself.
- `isConjugate_subset_closure`: hence a class meeting the closure of another
  class at its point lies in that closure.
- `isConjugate_of_closure_subset`: if the class of `p₀` is locally closed
  and the classes of `p₀` and `p₁` have the same closure, then `p₀` and
  `p₁` are conjugate. Write the class of `p₀` as `W ∩ Z` with `W` open and
  `Z` closed. Then `p₀ ∈ W` lies in the closure of the class of `p₁`, so `W`
  contains a conjugate `q` of `p₁`. And `q` lies in the closure of the class
  of `p₀`, which is contained in `Z`. So `q ∈ W ∩ Z` is conjugate to `p₀`.

## The induction

`orbitalIndependence` is proved by strong induction on the finite set `s`
(`Finset.strongInduction`). For empty `s` there is nothing to prove.
Otherwise choose `t ∈ s` whose class closure `C t` is maximal for inclusion
among the closures `C u`, `u ∈ s` (`Finset.exists_maximalFor`).

The point `p t` lies outside `C u` for every other `u ∈ s`. Otherwise
`C t ⊆ C u` by `isConjugate_subset_closure`, then `C u ⊆ C t` by
maximality. Then `p t` and `p u` would be conjugate by
`isConjugate_of_closure_subset`, against the pairwise non-conjugacy of `s`.
So `p t` lies in the open complement `U` of the finite union of the
closures `C u`, `u ∈ s \ {t}`.

If `O t ≠ 0`, the detection hypothesis gives a test `f` with support in `U`
and `O t f ≠ 0`. Such an `f` vanishes on every class `u ≠ t` of `s`, so the
support hypothesis gives `O u f = 0`. Evaluating `∑_{u ∈ s} a u • O u = 0`
at `f` leaves `a t · O t f = 0`, so `a t = 0`. In both cases
`a t • O t = 0`. Removing this term leaves a vanishing combination over
`s \ {t}`, and the induction hypothesis gives the remaining terms.
