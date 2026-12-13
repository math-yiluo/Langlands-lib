# The good regular elliptic locus

For a rational splitting $\sigma$, `kpTraceRationalCentralScalars` is the
subgroup of $K^\times$ whose scalar matrices lift under $\sigma$ into the
center of the full cover. It contains `kpTraceCentralScalars` by
`rationalScalarLift_mem_center_of_power` under the prescribed local symbol
condition.

This gives a formulation of the good-class criterion of Flicker and
Kazhdan, *Metaplectic correspondence* (1986), §3. Given the local theorem
`KPGoodRegularSupportStatement`, `good_rational_iff_central_mul_pow` says
that a regular elliptic $g$ has good lift precisely when it can be written
as $aI x^n$ with $a$ in this subgroup and $x^n$ regular elliptic. The
forward direction uses `exists_rational_central_mul_pow_of_good`.

The converse is independent of the local theorem. More generally, suppose
an extension of the adelic group has central kernel killed by $n$. Let $u$
project to a rational $x$ such that $x^n$ is regular semisimple. An element
centralizing the projection of $zu^n$ for central $z$ also centralizes the
projection of $u^n$. At every completion the power stays regular semisimple
by separability of its characteristic polynomial. Thus
`glCentralizer_pow_of_regular` and `kpAdelicGL_ext` give commutation with
$x$ adelically. The commutator with $u$ lies in the central kernel, so its
$n$-th power is trivial. The commutator power formula gives commutation
with $u^n$ and hence with $zu^n$ itself. This proves
`good_central_mul_rational_pow`.
