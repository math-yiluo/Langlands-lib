# Associated cocharacters from geometric exponential data

`GradedNilpotent.associatedCocharacterData` proves
`AssociatedCocharacterDataStatement`. It applies
`AssociatedConstruction.associated_of_exponentials` to the four geometric
results in `AssociatedExponentialStatement`. For the two nilpotent elements
of a rational Lie algebra triple, `eigenvectorContraction` gives the
contractions needed by `adjointExponentialExistence`. The two resulting
curves enter the word construction of `AssociatedCocharacterWord`.
`regularCurveAdRigidity` identifies curves from their adjoint actions and
their values at zero, and `wordParabolicComparison` supplies the conjugator
for automorphisms that scale the given nilpotent element.

## The trivial cocharacter

For $X=0$ the trivial cocharacter works. The zero vector lies in its
weight-two space, and centrality puts the entire Lie algebra in weight zero.
Every negative weight defines a nontrivial character of $\mathbb G_m$, so
disjointness of distinct weight spaces gives the centralizer condition.
Postcomposition and Galois transport preserve the trivial cocharacter.
The identity gives both conjugacies.

## A rational triple and the numerical bounds

Let $X\ne 0$ be contracted by a $k$-cocharacter. The contracted nilpotence
bound in `ContractedAdNilpotence` supplies $n$ with $A^n=0$ and $n+1<p$,
where $A=\operatorname{ad} X$ and $p=\operatorname{char} k$.
`mem_range_ad_sq_of_baseChange` from `GradedJacobsonMorozovProof` gives
$z$ over $k$ with $A^2z=X$. Hence $n>2$, in particular $p>3$. Set
$D=[X,-2z]$. Then $[D,X]=2X$ and $D$ belongs to the image of $A$.
The bounded triple lemma `exists_isSl2Triple_of_euler_mem_ad_range_bounded`
produces $Y$ over $k$ such that $(D,X,Y)$ is an $\mathfrak{sl}_2$ triple.
`lieBaseChange_triple` extends the three vectors to $L$, using bracket
compatibility and injectivity on Lie vectors.

The Galois extension $L/k$ is algebraic and hence perfect since $k$ is
finite. Its separable closedness implies algebraic closedness. For the rank
bound, embed $L$ in an algebraic closure of $k$ and extend each closed
embedding of a split torus in $G_L$ along this embedding. The comparison
isomorphism for iterated base change gives a split torus of the same rank
in the prescribed geometric fibre. The supremum defining the split rank
therefore satisfies the required bound.

## A single cocharacter

Apply `EigenvectorContractionStatement` to the pairs $(D,X)$ and $(-D,Y)$
over $L$. `AdjointExponentialExistenceStatement` yields polynomial additive
curves $f,g$ for the two contracted elements. `RegularCurveAdRigidityStatement`
identifies their conjugates under the antidiagonal word. The resulting
cocharacter has weight two on $X_L$ and no negative weights in the Lie
centralizer by `word_weights` and `centralizer_nonneg` in
`AssociatedCocharacterWeights`. In the same module `word_aut` uses rigidity
and `WordParabolicComparisonStatement` for conjugacy under scaling.

## Galois transport

For $\sigma\in\operatorname{Gal}(L/k)$ the action `curveAut` is the
coefficient action on $G(L)$ transported through `Lie.affineBaseChangeEquiv`.
It intertwines the adjoint action with the canonical semilinear action on
Lie vectors. Applying $\sigma$ to the polynomial coefficients represents
the curve $a\mapsto\sigma(f(\sigma^{-1}a))$. The initial point is still
the identity. Since $X_L$ comes from $k$, it is fixed by the semilinear
action. Termwise transport of the exponential shows equality of adjoint
actions, and rigidity identifies the curves. The same holds for $g$ because
$Y$ also comes from $k$.

`curveAut_cocharacterValue` translates the scheme transport into exactly
this action on values and inverse action on parameters. Both factors of
the diagonal word thus transform equivariantly. Rational point density on
$\mathbb G_m$ gives equality of cocharacters in `galois_word`. The Galois
conjugator can be taken to be the identity in the specified parabolic.
