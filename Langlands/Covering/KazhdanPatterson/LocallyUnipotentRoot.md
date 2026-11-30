# Unipotent roots of locally unipotent endomorphisms

Let \(k\) be a field and \(V\) a \(k\)-vector space of any dimension. An
endomorphism \(T\) of \(V\) is *locally unipotent* if \(T-1\) is locally
nilpotent: every vector is killed by some power of \(T-1\). For
\(k\) of characteristic zero and \(d\ge 1\), this module constructs the
\(d\)-th root
\[
T^{1/d}v=\sum_{n\ge0}\binom{1/d}{n}(T-1)^n v ,
\]
where only finitely many terms are nonzero for each \(v\). It proves that
\(T^{1/d}\) is locally unipotent with \((T^{1/d})^d=T\), and that it is the
only locally unipotent \(d\)-th root of \(T\). Consequently
\(S\mapsto S^d\) is a bijection on locally unipotent endomorphisms. This is
the linear-algebra fact used by Kaplan, Lapid and Zou in the proof of their
Lemma 3.4 (see Sources). The section on locally nilpotent endomorphisms
and power-series evaluation assumes only `[Field k]`. The section on
roots adds `[CharZero k]`, except for `add_pow_succ_apply`,
`IsLocallyUnipotent.mul` and `IsLocallyUnipotent.pow`, which do not use
it.

## Locally nilpotent endomorphisms

- `IsLocallyNilpotent N` for `N : Module.End k V` means
  `∀ v : V, ∃ m : ℕ, (N ^ m) v = 0`.
  `isLocallyNilpotent_iff_maxGenEigenspace_eq_top` identifies this with
  Mathlib's condition `N.maxGenEigenspace 0 = ⊤`.
- `add_pow_apply_eq_zero`: for commuting \(P\), \(Q\) with
  \(P^a v=0\) and \(Q^b v=0\), \((P+Q)^{a+b}v=0\). Each term of the
  binomial expansion (Mathlib's `Commute.add_pow'`) contains \(P^i\) with
  \(i\ge a\) or \(Q^j\) with \(j\ge b\). Hence
  `IsLocallyNilpotent.add`: the sum of two commuting locally nilpotent
  endomorphisms is locally nilpotent.
  `IsLocallyNilpotent.neg`: \(-P\) is locally nilpotent if \(P\) is.
- `mul_pow_apply_eq_zero`: if \(P\) commutes with \(A\) and
  \(P^a v=0\), then \((PA)^a v=A^aP^a v=0\). Hence
  `IsLocallyNilpotent.mul_right`: \(PA\) is locally nilpotent when \(P\)
  is locally nilpotent and commutes with \(A\).
- `injective_of_isLocallyNilpotent_sub_one`: if \(T-1\) is locally
  nilpotent, then \(T\) is injective. If \(Tw=0\), then
  \((T-1)^m w=(-1)^m w\) for all \(m\), and some such power vanishes.

## Evaluating power series at a locally nilpotent endomorphism

Fix `N : Module.End k V` with `hN : IsLocallyNilpotent N`.

- `commute_aeval N p`: \(N\) commutes with \(p(N)\) for every polynomial
  \(p\).
- `aeval_apply_eq_of_coeff_eq`: if \(N^m v=0\) and the polynomials \(p\),
  \(q\) have the same coefficients in degrees below \(m\), then
  \(p(N)v=q(N)v\), because \(X^m\) divides \(p-q\).
  `aeval_trunc_apply_eq`: for a power series \(f\) and two exponents \(m\),
  \(m'\) with \(N^m v=0\) and \(N^{m'}v=0\), the truncations
  `PowerSeries.trunc m f` and `PowerSeries.trunc m' f` (the sums over
  degrees below \(m\), resp. \(m'\)) take the same value at \(N\) on \(v\).
- `seriesEval hN f` is the endomorphism \(f(N)\). On \(v\) it applies the
  truncation of \(f\) below an exponent \(m\) with \(N^m v=0\), chosen
  with `Classical.choose`. By the previous item the choice does not matter.
  `seriesEval_apply` states \(f(N)v=(\sum_{i<m}f_iN^i)v\) for every \(m\)
  with \(N^m v=0\).
- `seriesEval_mul`, `seriesEval_add`, `seriesEval_C`, `seriesEval_one`,
  `seriesEval_X`: \((fg)(N)=f(N)g(N)\), \((f+g)(N)=f(N)+g(N)\), the
  constant series \(c\) gives \(c\cdot 1\), and \(X\) gives \(N\). The
  product formula uses Mathlib's
  `PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc`. Together these give the
  \(k\)-algebra homomorphism `seriesEvalAlgHom hN` from power series over
  \(k\) to `Module.End k V`, with `seriesEvalAlgHom_apply` unfolding it.
- `seriesEval_naturality`: let \(W\) be a second vector space,
  \(N'\) a locally nilpotent endomorphism of \(W\), and
  \(\varphi\colon V\to W\) linear with \(N'\circ\varphi=\varphi\circ N\).
  Then \(\varphi(f(N)v)=f(N')(\varphi v)\). Taking \(\varphi=A\),
  `commute_seriesEval`: every endomorphism \(A\) commuting with \(N\)
  commutes with \(f(N)\).
- `seriesEval_sub_constantCoeff_pow_apply`: if \(N^m v=0\), then
  \((f(N)-f_0)^m v=0\), where \(f_0\) is the constant coefficient. Indeed
  \(f(N)-f_0=N\,g(N)\) for the shifted series \(g\)
  (`PowerSeries.eq_X_mul_shift_add_const`), and \(g(N)\) commutes with
  \(N\).

## Roots

Assume `[CharZero k]`, so that \(k\) is a \(\mathbb Q\)-algebra.

- `IsLocallyUnipotent T` is `IsLocallyNilpotent (T - 1)`.
- `rootSeries d` is Mathlib's `PowerSeries.binomialSeries k ((d : ℚ)⁻¹)`,
  the series \(\sum_n\binom{1/d}{n}X^n\) of \((1+X)^{1/d}\).
  `binomialSeries_pow`: for \(r\in\mathbb Q\) and \(n\in\mathbb N\), the
  \(n\)-th power of the binomial series of \(r\) is the binomial series of
  \(nr\), by Mathlib's `PowerSeries.binomialSeries_add`. Hence
  `rootSeries_pow`: for \(d\ne0\), `rootSeries d ^ d = 1 + X`, using
  `PowerSeries.binomialSeries_nat`. `constantCoeff_rootSeries`: its
  constant coefficient is \(1\).
- `unipotentRoot d hT`, for `hT : IsLocallyUnipotent T`, is
  `seriesEval hT (rootSeries d)`, the series of \((1+X)^{1/d}\) evaluated at
  \(T-1\).
- `unipotentRoot_pow`: for \(d\ne0\), \((T^{1/d})^d=T\), applying the
  algebra homomorphism to `rootSeries_pow`.
- `unipotentRoot_sub_one_pow_apply`: if \((T-1)^m v=0\), then
  \((T^{1/d}-1)^m v=0\). Hence `isLocallyUnipotent_unipotentRoot`:
  \(T^{1/d}\) is locally unipotent.
- `commute_unipotentRoot`: an endomorphism commuting with \(T\) commutes
  with \(T^{1/d}\). `unipotentRoot_naturality`: for a locally unipotent
  endomorphism \(T'\) of \(W\) and a linear \(\varphi\colon V\to W\) with
  \(T'\circ\varphi=\varphi\circ T\),
  \(\varphi(T^{1/d}v)=T'^{1/d}(\varphi v)\).
- `add_pow_succ_apply` (no characteristic assumption): if \(R\) and \(D\)
  commute and \(D(Du)=0\), then
  \((R+D)^{n+1}u=R^{n+1}u+(n+1)\,R^n(Du)\).
- `eq_unipotentRoot` (uniqueness): for \(d\ne0\), a locally unipotent
  \(S\) with \(S^d=T\) equals \(T^{1/d}\).
- `IsLocallyUnipotent.mul` (no characteristic assumption): the product of
  two commuting locally unipotent endomorphisms is locally unipotent.
  `IsLocallyUnipotent.pow` (no characteristic assumption): every power
  \(S^n\) of a locally unipotent \(S\) is locally unipotent, by induction
  from `IsLocallyUnipotent.mul`.
- `unipotentRoot_mul`: for \(d\ne0\) and commuting locally unipotent
  \(T_1\), \(T_2\) (with a proof that \(T_1T_2\) is locally unipotent
  passed as `h₁₂`), \((T_1T_2)^{1/d}=T_1^{1/d}\,T_2^{1/d}\).
- `unipotentRoot_pow_self`: for \(d\ne0\) and locally unipotent \(S\),
  \((S^d)^{1/d}=S\) (with a proof that \(S^d\) is locally unipotent passed
  as `hSd`).

For \(d\ne0\), `IsLocallyUnipotent.pow`, `isLocallyUnipotent_unipotentRoot`,
`unipotentRoot_pow` and `unipotentRoot_pow_self` together say that
\(S\mapsto S^d\) is a bijection from the set of locally unipotent
endomorphisms to itself, with inverse \(T\mapsto T^{1/d}\).

## Proofs of uniqueness and of the product formula

For `eq_unipotentRoot`, put \(R=T^{1/d}\). Since \(S\) commutes with
\(S^d=T\), it commutes with \(R\). The difference \(D=S-R=(S-1)-(R-1)\)
is a sum of two commuting locally nilpotent endomorphisms, so it is
locally nilpotent. If \(D(Du)=0\), then `add_pow_succ_apply` with
\(d=n+1\) gives
\(Tu=S^du=(R+D)^du=R^du+d\,R^{d-1}(Du)=Tu+d\,R^{d-1}(Du)\). Since
\(d\ne0\) in \(k\) and \(R\) is injective
(`injective_of_isLocallyNilpotent_sub_one`), \(Du=0\). Induction on \(m\)
then shows that \(D^m v=0\) implies \(Dv=0\): from \(D^{m+2}v=0\), apply
the previous step to \(u=D^m v\) to get \(D^{m+1}v=0\). As \(D\) is locally
nilpotent, \(D=0\).

For `IsLocallyUnipotent.mul`, write
\(T_1T_2-1=(T_1-1)T_2+(T_2-1)\). The two summands commute, the first is
locally nilpotent by `IsLocallyNilpotent.mul_right`, and the second by
assumption. For `unipotentRoot_mul`, \(T_1^{1/d}\) and \(T_2^{1/d}\)
commute (each commutes with what the other commutes with, by
`commute_unipotentRoot`), so their product is locally unipotent with
\(d\)-th power \(T_1T_2\), and uniqueness applies.

## Related Library content

The module `Langlands.Group.GL.UpperUnipotentPowers` constructs, in
`upperUnipotentPowerRoot`, an \(e\)-th root of an upper-unipotent matrix by
a finite recursion; `upperUnipotentPowerRoot_pow` assumes only that \(e\)
is nonzero in the field. The present module treats endomorphisms of vector
spaces of arbitrary dimension in characteristic zero, uses the binomial
series, and proves uniqueness among locally unipotent endomorphisms.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659),
§3.1, proof of Lemma 3.4, printed p. 1047 (PDF p. 7): "For any vector
space \(V\) and a non-zero integer \(k\), the map \(T\mapsto T^k\) is a
bijection on the set of linear operators on \(V\) such that
\(T-\mathrm{id}_V\) is locally nilpotent. Its inverse, denoted
\(T\mapsto T^{1/k}\), is given by the Taylor series of \(x^{1/k}\) around
1", followed by the displayed series for \(T^{1/k}v\). The source's
vector spaces are complex; the proofs above are derived here and are not
given in the source.

Differences from the source:

- Only positive exponents \(d\) are treated; the source allows every
  nonzero integer. The field is any field of characteristic zero.
- The bijection is not packaged as a single equivalence; it is stated
  through the four declarations listed at the end of the section on roots.
- The commutation, naturality and product statements are not stated in
  the source.
