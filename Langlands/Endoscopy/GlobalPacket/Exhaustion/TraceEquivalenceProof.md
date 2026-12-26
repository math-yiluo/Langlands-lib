# A maximal graph intertwines the two actions

`traceEquivalence` proves `TraceEquivalenceStatement`. It applies the
statement's premise `TraceMatchStatement` to the action on orthogonal
complements and uses no proof of that premise.

## Construction of the partial isometry

A relation $s\subseteq H\times K$ is admitted if it is invariant under
the pairs of operators in $A$ and satisfies

$$
\langle x,x'\rangle=\langle y,y'\rangle
\quad\text{for every }(x,y),(x',y')\in s.
$$

Unions of chains preserve both properties, since any two points already
occur together in a member of the chain. Zorn's lemma gives a maximal
relation. Taking its linear span preserves both conditions by linearity
and sesquilinearity. Taking its closure preserves both by continuity.
Thus the maximal relation is a closed submodule $S$. The two coordinate
projections on $S$ are linear isometries, since its inherited product
norm is the maximum of two equal norms. Their ranges $M,N$ are closed by
completeness, and the two isometries identify $M$ unitarily with $N$.

## Traces on the complements

Graph invariance implies that the compressed actions on $M,N$ are
intertwined by this identification; on an invariant subspace the
compression is the restriction, by `subtype_orthogonalCompression_apply`.
Their traces coincide by invariance under unitary conjugation,
`operatorTrace_isometryConj`. Subtracting these equal traces in the
orthogonal compression formulas `operatorTrace_orthogonalCompression_add`
leaves equal traces on $M^\perp,N^\perp$. All four compressions are trace
class by those formulas. Invariance of
the complements follows by applying the original invariance to the
adjoint operators. Consequently the pairs of restricted operators on
the complements form a complex star algebra. In Lean `restricted` uses
the pointwise identities with the original operators on the two subspaces.

## Maximality and surjectivity

If the joint image on the complements were nonzero, the premise
`TraceMatchStatement`, applied to the restricted algebra on
$M^\perp\times N^\perp$, would give unit vectors $x\in M^\perp$, $y\in N^\perp$ with agreeing
coefficients. Adjoin $(x,y)$ and all its images under $A$ to $S$. The
coefficients give the required inner products with $(x,y)$, and products
of adjoints and operators give them between images. All cross terms with
$S$ vanish by orthogonality. This strictly enlarges the invariant
relation, contradicting maximality. Thus the joint image is zero. By
nondegeneracy both complements are zero, so the two closed ranges are
full. Composing the inverse of the first coordinate isometry with the
second now yields the required intertwiner.
