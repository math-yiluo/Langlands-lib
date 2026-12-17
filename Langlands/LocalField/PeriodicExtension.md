# Valuations on periodic subfields

Let $L/F$ be an extension of valued fields with $F$ a nonarchimedean
local field. Suppose an $F$-automorphism $\sigma$ of $L$ has fixed field
$F$ and preserves and reflects integrality. For $n>0$, put
$E=\operatorname{Fix}(\sigma^n)$. By `periodicSubfield_finite` the field
$E$ is finite over $F$. Give $E$ its spectral valuation.
`periodicValuativeExtension` proves that the inclusion $E\hookrightarrow L$
preserves and reflects the resulting valuation comparisons. The statement
takes the finite dimensional instance explicitly so that the spectral
structure in the conclusion can be used directly.

The proof uses the product
$$P_n(x)=\prod_{i=0}^{n-1}\sigma^i(x)$$
defined by `periodicProduct`. Applying $\sigma$ shifts the factors by one,
so if $\sigma^n(x)=x$, then the product is invariant. Applying this to the
restriction of $\sigma$ to $E$ shows that the product lies in the image of
$F$ (`periodicProduct_mem_base`). If the valuation ring is invariant in
both directions, $P_n(x)$ is integral exactly when $x$ is integral. Indeed,
either every factor has valuation at most one or every factor has valuation
strictly greater than one (`periodicProduct_integral_iff`).

Use this test twice on $E$. The restriction of the valuation from $L$
satisfies the invariance hypothesis by assumption. For the spectral valuation
it follows from invariance of the spectral norm under field automorphisms
over $F$. Both valuations agree on integrality of $P_n(x)$ by restriction
to $F$, hence on integrality of $x$. Mathlib's
`Valuation.isEquiv_iff_val_le_one` gives equivalence of the two valuations.

This is a field-theoretic step toward applying the local Picard count of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.14 and 8.2.10,
to positive powers of Frobenius. It allows one to use the local field
structure of $E$ while testing integrality in the ambient field $L$.
