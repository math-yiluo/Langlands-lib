# The normalized Jacquet character on regular block powers

`kpJacquetStarFormula` proves `KPJacquetStarFormulaStatement` by applying `kpJacquetStarFormula_of` to `kpContractingBlockGeometry`, `kpContractingJacquetCharacter` and `kpRegularBlockStar`. The proof follows the character calculation in J. Zou, *Local metaplectic correspondence and applications*, §3.3, proof of Proposition 3.10(2), equations (3.4), (3.7) and (3.8), using the full-group relation (3.2). The argument here uses regularity of each block power and a finite-dimensional translation argument.

Choose a block scalar $z$ with entries successive powers of an element of absolute value greater than one. Absolute values increase strictly with the block index, both for $z$ and for $z^n$. The corresponding lift $Z$ of the embedded $z^n$ is central in the covered Levi by `kpLeviStar_translates`.

First suppose the linear Jacquet character at $z^j t$ is $u^j d(t)$ for all tuples of roots $t_i^n=x_i^n$, with a common complex unit $u$. Block geometry gives finitely many such tuples, all regular in each block. Hence the linear comparison and geometry hold simultaneously for every tuple when $j$ is sufficiently large. Multiplying the linear comparison by the ambient Weyl factor cancels the half modulus and leaves the product of the original block Weyl factors times $u^j d(t)$.

Apply the full-group relation at the embedding of $z^j x$. Geometry for $z^n$ and $x^n$ makes its power regular and puts every ambient root in the Levi. The block star identity and scalar covariance identify the ambient star with $Z^j$ times the original block star. Applying the same identities to the translated roots allows `kpLeviStar_ratio` to cancel the common shift. The covered comparison supplies admissibility and the normalized character value on this translate. `JacquetStar.compare` reindexes the sum and cancels the half modulus at the power, giving

$$
u^j C^{-1}\,\mathrm{traceSum}(x,d),
$$

where $C$ is the ambient lift constant. The covered normalized Jacquet module has finite length by `kpNormalizedJacquet_hasFiniteLength_of_isIrreducible`. Applying `hasCharacterValue_of_central_tail` recovers the value at the original block star.

For a zero linear Jacquet module take $u=1$ and $d=0$ by `kpLinearValues_zero`. For an external tensor, `kpLinearValues_external` gives a common multiplier and the product of block characters for $d$. Then `JacquetStar.traceSum_external` yields exactly the product of normalized block root traces, with the single ambient constant outside the product.
