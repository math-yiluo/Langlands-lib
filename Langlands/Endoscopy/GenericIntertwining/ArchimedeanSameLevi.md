# Unnormalized same-Levi and Weyl integrals on smooth induction

Let \(P,Q\) be `ParabolicPair`s in a real reductive group and let
\(\sigma\) be an irreducible tempered Hilbert representation of the zero
Levi of \(P\). For a Weyl lift \(w\) carrying the split component of \(P\)
to that of \(Q\), `w.unnormalizedTempered` constructs the meromorphic family
of unnormalized intertwiners for AGIKMS, arXiv:2410.13504v3, §1.7.
With \(F(g)=f(g^{-1})\), its initial formula is

\[
 (J(w,\sigma,\nu)F)(g)=
 \int_{(wN_Pw^{-1}\cap N_Q)\backslash N_Q} F(gu^{-1}w)\,d\mu([u]).
\]

The integral takes values in the inducing Hilbert space. Its input ranges
over the whole smooth normalized induction. The target data are the pullbacks
`w.act σ` and `w.parameter ν`. The construction uses the real reductive MAN
model without a connectedness assumption, so it also applies to disconnected
real points and to complex groups presented in this model.

## Common Levi

Given `h : P.splitPart = Q.splitPart`, `sameLevi h` uses the identity
representative. The induced maps on the zero Levi and split Lie algebra
preserve the underlying elements. `sameLevi_intersection` identifies the
subgroup defining the left quotient with \(N_P\cap N_Q\) inside \(N_Q\).
Thus `sameLevi_integral` gives

\[
 (J_{Q\mid P}(\sigma,\nu)F)(g)=
 \int_{(N_P\cap N_Q)\backslash N_Q} F(gu^{-1})\,d\mu([u]).
\]

Taking \(Q=\widetilde w_1^{-1}P_2\widetilde w_1\) recovers the integral
in AGIKMS Appendix A.6 before the scalar normalizing factor. The general
Weyl formula above is proved directly.

## Measure and convergence

The measure is a Borel measure finite on compact sets with `w.MeasureLaw μ`.
This specifies right invariance and the pushforward by conjugation by
\(m\exp X\) as \(e^{\rho_P(w^{-1}X)-\rho_Q(X)}\mu\).
Here \(m\) belongs to the target zero Levi and \(w^{-1}X\) denotes the
split pullback. The measure and these change-of-variables laws are inputs.
The construction keeps the supplied scale of the measure.

For `a` the resulting continuation, `a.exists_chamber` gives \(c\geq 0\).
The open chamber \(\operatorname{Re}\nu(H_\alpha)>c\) for all positive
source roots, with \(H_\alpha\) the trace dual, is nonempty. The scalar
weight is integrable there by `exists_integrable_weight` and
`hasOppositeRepresentatives`. Openness places the chamber in the interior
of weight convergence, the initial region of the continuation.
There `a.value` is the unique \(G\)-intertwiner realizing the absolutely
convergent integral, by `realizes_value` and `unique_realizes`. It is
continuous for the topology of uniform convergence of all right derivative
words on the maximal compact, by `continuous_value`.

## Meromorphic continuation

The zero Levi is its own zero group, so temperedness implies unitarity.
In fact `w.unnormalized` works for every irreducible unitary inducing
representation. It applies `continuationOfIrreducible`, which uses the
Casimir polynomial identities and the determinant shifts, with the quotient
representatives supplied by `hasOppositeRepresentatives`.

The family is defined on the dense open set `a.domain`. Its total Lean
function `a.value` uses zero outside this domain as a convention.
`meromorphic_unnormalizedTempered` gives meromorphic continuation on the
full complex split dual after transporting a flat input from any fixed source
picture and testing the output by any continuous linear functional in any
fixed smooth target picture.

`a.compact_denominator` uses the increasing open cover by shifted regions
to put any compact parameter set inside one connected open region.
The corresponding entire denominator is nonzero somewhere there by density.
By `a.clear` it clears the operator on the intersection with `a.domain`.
The numerator consists of continuous intertwiners, and `regular_smooth`
gives holomorphic scalar tests throughout that region, even for entire
combinations of flat sections. Thus the denominator works simultaneously
for all these inputs, target pictures and tests.
