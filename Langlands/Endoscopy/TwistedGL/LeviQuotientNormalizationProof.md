# Uniqueness of the normalized identification on the Levi quotient

`leviQuotientNormalization` proves
[`LeviQuotientNormalizationStatement`](LeviQuotientNormalizationStatement.md).
In AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §1.9, p. 28, the normalization on
the inducing representation comes from a Whittaker functional on the
standard module of the Levi. The lower square of the right rectangle in
§3.4, pp. 72–73, uses the induced map on the quotient. Here we show that
for fixed surjective row maps the normalization determines the tensor on
the quotient, even when the individual block equivalences may vary.

## Normalization on the rows

Write \(Y_i\) for the standard module in row \(i\) of `refinedBlocks`.
The equivalence `yEquiv` identifies it with the normalized induction of
the tempered blocks at the row's real exponents viewed in \(\mathbb C\).
Each row has positive rank. The real parts are weakly decreasing, so
`standardEndomorphism` gives scalar endomorphisms of this induction.
`temperedInductionWhittaker` gives a nonzero spanning Whittaker functional
for the specified additive character. Conjugating endomorphisms by
`yEquiv` and pulling back functionals by `Whittaker.functionalsCongr`
gives `HasWhittakerBlocks` for \(Y\).

Let \(b,b'\) be two normalized families on the quotients. Their descent
witnesses give normalized families \(a,a'\) on the row standard modules.
Both source families for these witnesses are heterogeneously equal to
the same permuted pinned twist of \(Y\). Transitivity gives equality of
the two source families on the common shape. We can therefore apply the
uniqueness clause of
[`LeviTensorNormalizationStatement`](LeviTensorNormalizationStatement.md)
with the given permutation and character invariance. It yields
\(\bigotimes_i a_i=\bigotimes_i a'_i\). Precomposing with the common
reversal, permutation and cast gives equality of the endomorphisms
\(L_Y(a)=L_Y(a')\) defined by `leviIdentification`.

## Descent and induction

Set \(Q=\bigotimes_i q_i\). For any vector \(y\) in the tensor of the
permuted twisted quotients, undo `blockTensorCast`, `tensorReindex` and
`thetaTensor` in that order to obtain a vector \(x\) in the tensor of
\(J\). Since each \(q_i\) is surjective, `FiniteTensor.piTensorMap_surjective`
gives \(x=Qw\). The two descent identities now give
\[
 (\bigotimes_i b_i)y = L_J(b)Qw = QL_Y(a)w
 = QL_Y(a')w = L_J(b')Qw = (\bigotimes_i b'_i)y .
\]
This proves equality on the entire tensor without any genericity
assumption on the quotients.

At parameter zero, `induceBlocks` applies this tensor map to each value
of a section. Section extensionality (`induced_ext`) gives equality of
the two resulting sections. Thus in either direction of `IsTwistedValue`
we retain the same pinned pullback and normalized intertwining map for
the given self-dual measure. Only the last factor of the composite uses
the block equivalences, and it agrees on every section. This proves the
equivalence for every proposed operator, without assuming existence of
a twisted value.
