# Pairing extension cocycles with tensor invariants

Use a normalized two-cocycle $c$ on a finite group $G$ with abelian
coefficients $A$. Let $E$ be its extension, $S$ its splitting module and
$D$ an integral representation of $G$. For the [universal crossed
homomorphism](CocycleSplittingUniversal.md) $u:E\to S$, `normSymbol` is
$$
 p(x,d)=N(u(x)\otimes d)\in (S\otimes D)^G.
$$
Here $N$ sums the diagonal translates. The identity for $u(xy)$ and
invariance of the norm under translation give `normSymbol_mul`,
$$
 p(xy,d)=p(x,d)+p(y,\bar x^{-1}d),
$$
where $\bar x$ denotes the image of $x$ in $G$.

Let $B$ be any module over the lifted integers and let
$z:E\to\operatorname{Hom}(D,B)$ satisfy this same identity on evaluation.
`exists_invariant_lift` applies `existsUnique_symbol_lift` with action
on homomorphisms by precomposition with $g^{-1}$. The resulting map
$S\to\operatorname{Hom}(D,B)$ defines a linear form $S\otimes D\to B$
that is invariant under the diagonal action and sends $u(x)\otimes d$
to $z(x)(d)$.

Now assume $D$ is free over the lifted integers and the class of $c$
satisfies `Tate.IsTateClass`. `existsUnique_normSymbol_lift` realizes $z$
uniquely as $z(x)(d)=f(p(x,d))$ for a linear form
$f:(S\otimes D)^G\to B$. The invariant form descends to coinvariants.
Compose it with the inverse of the [norm isomorphism](CocycleSplittingTensor.md).
For uniqueness, `normSymbol_ext` first tests the forms after composition
with $N$ on pure tensors by `symbol_ext`, then uses surjectivity of the norm.
This comparison is algebraic and concerns cocycles before quotienting by
coboundaries.
