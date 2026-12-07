# Jacquet functionals on a free surviving orbit

This file works with a smooth induced representation \(\operatorname{Ind}_P^G\rho\), a
subgroup \(U\) with smooth character \(\theta\), and a representative \(w\) of a
\(P\)-\(U\) double coset. It assumes a `SmoothInducedOrbitLocalization`: an
identification of the \((U,\theta)\)-coinvariants of the induced representation
with those of the functions compactly induced from the orbit stabilizer, together
with lifts of compactly induced functions realized by restriction to the cell
\(w^{-1}U\). Throughout, \(G\) is a Hausdorff non-archimedean topological group, \(U\)
carries its Borel \(\sigma\)-algebra, the stabilizer is trivial (`Subsingleton`), and
\(\mu\) is a right-invariant measure on \(U\) that is finite on compact sets.

## The Fourier functional

For a linear form \(\ell\) on the inducing space, `compactFourierFunctional` is
\[
g\longmapsto\int_U\theta(q^{-1})\,\ell\bigl(g(q)\bigr)\,d\mu(q)
\]
on compactly induced functions. The integrand is locally constant with compact
support (`integrable_compactFourierIntegrand`); compact support uses that the
stabilizer is trivial. Right translation by \(u\) multiplies the integral by
\(\theta(u)\), by right invariance of \(\mu\)
(`compactFourierFunctional_translate`). So the functional descends to the twisted
coinvariants as `compactFourierCoinvariant`.

## The Jacquet functional

`openOrbitJacquetFunctional e μ ℓ` is the composite of the quotient map to the
\((U,\theta)\)-coinvariants, the localization equivalence and the descended
Fourier functional. Its value on \(f\) is the Fourier integral of any compact
function whose class corresponds to that of \(f\)
(`openOrbitJacquetFunctional_of_equiv`). It satisfies:

- `openOrbitJacquetFunctional_translate`: translating \(f\) by \(u\in U\)
  multiplies the value by \(\theta(u)\);
- `openOrbitJacquetFunctional_add` and `openOrbitJacquetFunctional_smul`: the value
  is linear in \(\ell\);
- `truncatedJacquetIntegral_eventually_eq_openOrbitJacquetFunctional`: assume in
  addition that every compact subset of \(U\) lies in a compact subgroup of \(U\)
  (`IsLimitOfCompactSubgroups U`) and that \(U\) has a compact open subgroup
  \(K_0\). Then for each \(f\) there is a compact open subgroup \(B\) of \(U\) such
  that every truncated Jacquet integral `truncatedJacquetIntegral` of \(f\) over a
  compact open subgroup containing \(B\) equals the Jacquet functional, for every
  \(\ell\). This is the stabilization theorem `truncatedJacquetIntegral_stabilizes`,
  under the same two hypotheses, applied to a compact representative of the
  localized class. Both hypotheses are needed: for the discrete group
  \(U=\mathbb Z\) the only compact open subgroup is \(\{0\}\), and the truncated
  integral over it is \(\mu(\{0\})\,\ell(f(w^{-1}))\), which in general differs from
  the finite sum giving the Jacquet functional.

## Test vectors

Let \(K\) be a compact open subgroup of \(U\) on which \(\theta\) is trivial, and let
\(v\) be a vector. The compactly induced function equal to \(v\) on \(K\) and zero
elsewhere is the double coset section `compactDoubleCosetSection` at the identity.
Its lift gives a smooth function \(f\) with \(f(w^{-1}q)=\mathbf 1_K(q)\,v\) for all
\(q\in U\), and every Jacquet functional takes the value \(\mu(K)\,\ell(v)\) on \(f\)
(`exists_openOrbitJacquetFunctional_eq_measure_mul`). If moreover
\(\mu(K)\neq0\), then \(\ell\mapsto\) `openOrbitJacquetFunctional e μ ℓ` is injective
(`openOrbitJacquetFunctional_injective`).

## Provenance

These are the Jacquet integrals \(\lambda_\eta\) of Kazhdan and Patterson,
*Metaplectic forms* (1984), §I.3, printed p. 74, and the test vectors are those of
their Lemma I.3.1, printed pp. 74–75, supported on \(\tilde B_*\eta Lw_0\) for a
small compact open \(L\); there \(K\) plays the role of
\(N\cap w_0^{-1}Lw_0\). Here the evaluation at \(\eta\) is replaced by an arbitrary linear
form on the inducing space. The formalization realizes the integrals through the
localization of the twisted coinvariants onto the open cell and the stabilization
of truncated integrals, so no convergence hypothesis on the inducing data is
needed.
