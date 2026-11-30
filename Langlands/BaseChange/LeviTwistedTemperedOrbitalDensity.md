# Twisted tempered trace detection on a standard Levi

## Density at a fixed rank

`TwistedTemperedOrbitalDensityAt F E σ l n hE` is the assertion of
`TwistedTemperedOrbitalDensityStatement` for one choice of the nonarchimedean
local field \(F\) of characteristic zero, the cyclic \(F\)-algebra \(E\) with
generator σ of order \(l\), and the rank \(n\). The topology and Borel
σ-algebra on \(\operatorname{GL}_n(E)\) are the ones the statement uses. For
every Haar measure \(\mu\) on \(\operatorname{GL}_n(E)\) and every
Schwartz–Bruhat function \(\varphi\), suppose the twisted traces of
\(\varphi\) vanish for all irreducible admissible tempered representations
with carriers in `Type uW` and all their σ-intertwiners. Then the σ-orbital
integral of \(\varphi\) vanishes at every σ-regular \(\delta\), for every
right Haar measure on the σ-centralizer and every compatible quotient
measure. `twistedTemperedOrbitalDensityStatement_iff` states, by `Iff.rfl`,
that the statement is equivalent to this assertion for all such data with
\(0<n\). This form lets a proof of density at \(\operatorname{GL}_n\) use
density at smaller ranks only.

## Levi product criterion

`leviTwistedTemperedOrbitalDensity_of_blocks` deduces the finite Levi product
criterion from `TwistedTemperedOrbitalDensityAt` at each block size of a
block shape \(B\) of \(n\). Let \(M=\prod_i G_i\), where
\(G_i=\operatorname{GL}_{n_i}(E)\) are the blocks of the standard Levi of
\(B\). Suppose the twisted traces on a Schwartz–Bruhat function \(\psi\) on
\(M\) vanish for every external tensor product of irreducible admissible
tempered factors equipped with their σ-intertwiners. At any \(d=(d_i)\) with
each \(d_i\) σ-regular, the twisted orbital integral of \(\psi\) vanishes for
every compatible quotient measure. The individual blocks can have nonelliptic
norms. `leviTwistedTemperedOrbitalDensity` is the same criterion with the
block hypotheses supplied by `TwistedTemperedOrbitalDensityStatement`, using
the positivity of the block sizes.

This is the finite product consequence of Arthur–Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1,
Proposition 2.7, printed pp. 15–17. The registered source is
`arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
The single-group assertion is the premise of this theorem.

## Tensor argument

`SchwartzBruhat.span_piTensor` expresses \(\psi\) as a finite linear
combination \(\sum_j c_j\bigotimes_i f_{ji}\). For testing functionals
\(t_k\) on the factors other than a chosen \(i\), the resulting partial test on
\(G_i\) is
\[
  \sum_j \left(c_j\prod_{k\ne i} t_k(f_{jk})\right) f_{ji}.
\]
If all factor traces vanish on this partial test, factor density permits
replacing a trace at \(i\) by the orbital integral functional at \(d_i\).
Induction on the set of replaced coordinates gives the vanishing of the
product orbital integral. `twistedDistribution_external_piTensor` factors
the trace on a pure tensor using `FiniteTensor.isAdmissible_external` and the
action of `leviTensorIntertwiner_tprod` on pure tensors of vectors.

## Measures and integrability

Choose a Haar measure on each block. `generalLinear_isMulRightInvariant`
gives right invariance, and `orbitalMeasureExistence` gives Haar measures on
the twisted centralizers and compatible factor quotient measures using the
associated regular norms. The cyclic norm of \(d_i\) is regular semisimple
because it is conjugate to the base change of the associated norm.
`continuous_hasCompactSupport_cyclicTwistedOrbitFunction` makes each factor
orbit pullback continuous with compact support, and regularity of the
compatible measure gives its integrability.

The Levi twisted centralizer is the product of the factor centralizers.
The proof transports their product Haar measure by
`subgroupContinuousMulEquiv` and `piSubgroupHomeomorph`, and uses
`Measure.pi_map_pi` to identify its pushforward into \(M\) with the product
of the factor pushforwards. `compatibleMeasureExists` supplies a quotient
measure for this centralizer measure and the product Haar measure on \(M\).
`piTwistedOrbitalIntegral` gives both integrability and the orbital integral
product formula on pure tensors. Linearity of pullback and the spanning
assertion extend integrability to every Schwartz–Bruhat function on \(M\).

The given Haar measure on \(M\) is a nonzero multiple of product Haar by
`Measure.isMulLeftInvariant_eq_smul`. The trace scales by that scalar by
`integratedAction_nnreal_smul_measure` and linearity of `twistedDistribution`
in the intertwiner. On the centralizer,
`exists_eq_smul_of_isMulRightInvariant` compares the given right Haar
measure with the product choice. `IsCompatible.smul_eq_smul` compares the
two quotient measures, and `integral_smul_nnreal_measure` transfers the
vanishing to the given quotient.
