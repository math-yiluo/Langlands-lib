# Relative root differences in a tame Howe factorization

## Setting

Let \(K\) and \(L\) be finite extensions of a non-archimedean local field \(F\).
Write \(\mathfrak o_K\) for the integral closure of \(\mathfrak o_F\) in \(K\),
and \(\mathfrak p_K\) for its maximal ideal. In Lean they are
`subfieldIntegers F K` and `subfieldMaximalIdeal F K`. The norm on \(L\) is
the spectral norm extending the local-field norm on \(F\).

Waldspurger VII 1 uses a factorization \(\gamma=\delta\gamma'\) with
\(\gamma'\) a principal unit. The construction in `TameHoweFactorization`
gives \(\delta^n=\pi_F^a\zeta\), where \(n\) divides the tame ramification
index and \(\zeta\) is a root of unity of order prime to the residue
characteristic. Raising this equality to the order of \(\zeta\) gives
\(\delta^N\in F\) with \(N\) invertible in \(\mathfrak o_F\). The root
comparison below uses this power relation and the principal unit condition.

## Statement

`HoweFactorizationRootDifferencesStatement` takes
\(\delta\in K^\times\), \(y\in\mathfrak o_K\) with \(y-1\in\mathfrak p_K\),
and an exponent \(N\) invertible in \(\mathfrak o_F\) such that
\(\delta^N\) is the image of an element of \(F\). For any finite set \(S\)
of ordered pairs of \(F\)-embeddings from \(K\) to \(L\), it gives

\[
\prod_{(\sigma,\tau)\in S}
  \left|\frac{\tau(\delta y)}{\sigma(\delta y)}-1\right|
=
\prod_{\substack{(\sigma,\tau)\in S\\\sigma(\delta)=\tau(\delta)}}
  \left|\frac{\tau(y)}{\sigma(y)}-1\right|.
\]

`norm_relativeRootDifference_of_howeFactorization` proves the pointwise
comparison. The factor on the left equals the corresponding factor for \(y\)
when the images of \(\delta\) agree, and equals \(1\) when they differ.
This is the factor comparison used in the proof of VII 3, part (i),
following equation (1).

## Proof

Each embedding restricts to the integral closures by `AlgHom.mapIntegralClosure`.
If \(x\) belongs to the maximal ideal of \(\mathfrak o_K\), its image belongs
to the maximal ideal of \(\mathfrak o_L\). For \(x\ne 0\), this follows
by reflecting integrality of \(x^{-1}\) through the embedding. Thus the
images of \(y\) each have residue \(1\), and their norms are \(1\).

When \(\sigma(\delta)=\tau(\delta)\), their common, nonzero image cancels.
Otherwise \(r=\tau(\delta)/\sigma(\delta)\) is a nonidentity \(N\)-th root
of unity, so \(r\) is integral and its residue differs from \(1\).
The latter claim uses
`TameHoweFactorization.eq_one_of_pow_eq_one_of_sub_one_mem` with \(N\)
invertible in \(\mathfrak o_L\). Consequently \(r\tau(y)-\sigma(y)\) has
nonzero residue and is an integer unit of norm \(1\). Dividing by
\(\sigma(y)\) expresses the relative root difference of \(\delta y\) as
a ratio of two elements of norm \(1\).

`howeFactorizationRootDifferences` uses `Finset.prod_filter` to apply
the pointwise comparison to each pair in \(S\).

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires: un lemme fondamental*, Canad. J. Math. 43 (1991), 852–896,
VII 1 (the factorization, printed p. 886) and VII 3 (i), equation (1)
and the comparison of individual root factors (printed p. 888).
[Article](https://doi.org/10.4153/CJM-1991-049-5)
