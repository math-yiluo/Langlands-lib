# Comparing grade-kernel and Lie lattice indices along one direction

`GradeKernelStepIndexStatement` is an internal input for
`GradeKernelLieMassStatement` of `FacetGradeKernelVolumeInputs`. It concerns
one step of a subdivision, before choosing measures. This module states the
comparison without proving it.

Take the realized chart `C` on roots `R` normalized by words `w` on `W`,
transport `t`, finite residue field `k`, local field `F`, frames and grading
of the mass statement. Assume `WaldspurgerGood N (ringChar k)` and that the
rank of the character lattice is at most `N`. For chart coordinates `f` and
two rational positions `v`, `v'` satisfying the transport equations, write
`A_v` for the grade kernel in the rational points (`FacetHeightLawInputs`)
and `S_v` for the strict depth-zero Lie lattice (`FacetReduction`).

Assume a positive grid denominator `e` for the valuations of `f` and
`NoCrossing R e v v'` of `FacetFixerSteps`. Thus two grid values shifted by
root values or zero cannot reverse their strict order between the two
positions. Ties are allowed at either end. Assume also that `A_v'` lies
in the full fixer at `v`. On every root in `R` the change from `v` to
`v'` must be the value of `δ c` for a positive rational `δ` and an
integral linear form `c` on the
character lattice invariant under all `t.weight τ`. Its distinct integer
root values, together with zero, must remain distinct modulo the residue
characteristic (`SeparatesWeights` in `FacetGradeKernelLieInputs`).

The conclusion is the equality of relative indices
\[
[A_{v'}:A_{v'}\cap A_v]=[S_{v'}:S_{v'}\cap S_v].
\]
Neither pair needs to be nested. The reason for this formulation is that
for two compact open subgroups the quotient of their masses is the quotient
of their indices over the intersection (`real_eq_relIndex_div_mul` in
`FacetLeviMassIndex`). Reversing the step and negating `c` gives the other
index comparison, once the reverse fixer inclusion has been obtained.
A chain of such steps would therefore give proportional masses at its
endpoints.
