# Putting pure factors in weight order

Fix a separated finite type scheme over a finite field, a prime $\ell$
invertible on it, and an embedding
$\iota:\overline{\mathbf Q}_\ell\hookrightarrow\mathbf C$. Fix one
perverse degree $n$. Purity below refers to the arithmetic complex
itself, so no additional shift by $n$ is applied to its weight.

`HasPureFactors` is membership in a finite iterated extension of objects
concentrated in perverse degree $n$, each pure of some real weight.
The index $m$ of `extensionProductIter` counts the number of extensions,
so $m=0$ allows a single pure object. There is no prescribed order on
the weights.

`PureExtVanishing` requires that for pure objects $A,B$ in this degree
of respective weights $v<w$, every arithmetic morphism $A\to B[1]$
vanish. This is stronger than asking that these morphisms vanish after
base change to the algebraic closure.

Under this hypothesis, `WeightFiltrationStatement` says that having pure
factors is equivalent to having an `ArithmeticWeightFiltration`, where
the successive factors have nondecreasing weights. It also asserts that
the latter property contains a zero object, is invariant under isomorphism
and is preserved by extensions in the triangulated category.

This is the ordering argument underlying Beilinson, Bernstein and Deligne,
*Faisceaux pervers*, Astérisque 100 (1982), Theorem 5.3.5 and Lemma 5.3.6,
printed pp. 136–137. The statement leaves the arithmetic vanishing and the
existence of pure factors for mixed objects as separate mathematical inputs.
It allows consecutive equal weights and makes no uniqueness claim.
