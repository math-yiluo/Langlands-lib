# Positive systems for parameters on a compact Cartan

Let \(\mathfrak t\) be a compact Cartan subalgebra and \(\lambda\) a
complex-valued real linear form on it. The trace form identifies the
pairing of \(\lambda\) with a root \(\alpha\) with
\(\operatorname{Im}\alpha(H_\lambda)\), where \(H_\lambda\) is the
trace dual of \(\operatorname{Im}\lambda\) with the sign convention in
`IsCorootVector`.

The roots are finite by `compactCartanCharacterData`. They take purely
imaginary values by `compactCartanRootNegation`. Thus their imaginary
parts are nonzero real linear forms, and their kernels are proper
hyperplanes. The proof chooses a vector \(Y\) outside their union.
For a sufficiently small positive \(s\), each nonzero imaginary root
value on \(H_\lambda\) keeps its sign on \(H_\lambda+sY\). The root
values that vanish on \(H_\lambda\) become nonzero by the choice of
\(Y\). Consequently \(H_\lambda+sY\) is regular and its positive
system makes \(\lambda\) dominant.

The definition `compactCartanPositiveFinset` takes the roots with
positive imaginary value on a given element. For a regular element
this gives the finite positive system axioms of
`IsCartanPositiveSystem`. Root negation reverses the sign, and root
addition adds the imaginary values. `rho_coe_finset_eq_rhoFunctional`
identifies the set and finite-set half sums on any finite set of forms.
