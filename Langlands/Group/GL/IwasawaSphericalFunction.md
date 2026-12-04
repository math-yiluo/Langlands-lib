# Positive spherical functions from Iwasawa exponents

Let \(F\) be a nonarchimedean local field and \(\varpi\in F^\times\) an
element of order one. Every \(g\in\mathrm{GL}_{m+1}(F)\) has an Iwasawa
decomposition \(g=u\,\varpi^{\lambda}k\) with \(u\) upper unipotent,
\(\varpi^\lambda=\mathrm{diag}(\varpi^{\lambda_1},\dots,
\varpi^{\lambda_{m+1}})\) and \(k\in\mathrm{GL}_{m+1}(\mathcal O_F)\),
and the exponent \(\lambda\in\mathbb Z^{m+1}\) is determined by \(g\).
The Library's module `Langlands.Representation.Whittaker.Iwasawa` proves
this for a uniformizing element and defines the exponent `exponent`.
For a character \(\chi\) of \(\mathbb Z^{m+1}\) with positive real
values this module defines the function
\[
\Psi_\chi(u\,\varpi^\lambda k)=\chi(\lambda)\in(0,\infty),
\]
a positive function of the same shape as the spherical vector
\(u\,a\,k\mapsto\chi\delta^{1/2}(a)\) of an unramified principal series
(W. Casselman, *The unramified principal series of p-adic groups I*,
Compositio Math. 40 (1980)). It works with values in
`ℝ≥0∞` so that integrals of \(\Psi_\chi\) are Lebesgue integrals of
nonnegative functions.

## Exponents for an element of order one

`isUniformizingElement_of_ord_eq_one` shows that an element \(\pi\) with
`FML.ord F π = 1` is a uniformizing element of the canonical valuation,
so that the Library's Iwasawa results apply to it.
`maximalCompact F m` is \(\mathrm{GL}_{m+1}(\mathcal O_F)\) in the form
`Conductor.integralSubgroup` used by those results; it is open
(`isOpen_maximalCompact`).

`iwasawaExponent hπ g` is the exponent of \(g\) for \(\pi\). It is
invariant under right multiplication by \(\mathrm{GL}_{m+1}(\mathcal
O_F)\) (`iwasawaExponent_mul_integral`) and left multiplication by the
upper unipotent group (`iwasawaExponent_unipotent_mul`), and it is
additive under left multiplication by diagonal powers of \(\pi\)
(`iwasawaExponent_torus_mul`: the exponent of \(\pi^\lambda g\) is
\(\lambda\) plus that of \(g\)). The last uses `torus_add`
(\(\pi^{\lambda+\lambda'}=\pi^\lambda\pi^{\lambda'}\)) and
`diagonalUnits_conj_mem_upperUnipotent`: a diagonal matrix normalizes
the upper unipotent group, so \(\pi^\lambda u\varpi^{\mu}k=
(\pi^\lambda u\pi^{-\lambda})\pi^{\lambda+\mu}k\).
`iwasawaExponent_torus` and `iwasawaExponent_one` evaluate it on
\(\pi^\lambda\) and on \(1\).

## The spherical function

`ExponentCharacter m` is the type of homomorphisms from the additive
group \(\mathbb Z^{m+1}\) (written multiplicatively) to the positive
reals \(\mathbb R_{>0}\). For such \(\chi\), `spherical hπ χ g` is
\(\chi(\lambda(g))\) as an element of `ℝ≥0∞`. It is never \(0\) and
never \(\infty\) (`spherical_ne_zero`, `spherical_ne_top`); it is right
\(\mathrm{GL}_{m+1}(\mathcal O_F)\)-invariant, left invariant under the
upper unipotent group, satisfies
\(\Psi_\chi(\pi^\lambda g)=\chi(\lambda)\Psi_\chi(g)\)
(`spherical_torus_mul`) and \(\Psi_\chi(1)=1\). It is locally constant
because \(\mathrm{GL}_{m+1}(\mathcal O_F)\) is open, hence continuous
(`continuous_spherical`).

`eq_mul_spherical` is the uniqueness statement: a function
\(\varphi\) to `ℝ≥0∞` that is left invariant under the upper unipotent
group, right invariant under \(\mathrm{GL}_{m+1}(\mathcal O_F)\) and
satisfies \(\varphi(\pi^\lambda g)=\chi(\lambda)\varphi(g)\) equals
\(\varphi(1)\Psi_\chi\). This follows from the Iwasawa decomposition.
