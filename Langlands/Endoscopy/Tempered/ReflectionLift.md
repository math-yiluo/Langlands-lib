# Comparing good reflections with their signed matrices

`reflectionLift` proves `ReflectionLiftStatement`. Write $r_j$ for the chosen
representative of the reflection at a good position $j$. We construct a single
orthogonal frame in which, for every such $j$, an element $y_j$ of the identity
component makes $e(y_j r_j)$ read as the prescribed one-block reflection. This
proves the first alternative of `InducedLabels.ReflectionChart` throughout.

## The common frame and the matrix representative

Keep the given field extension and ambient group isomorphism $e$. In the block
case take the supplied splitting root $b$. In the wing case take the image of
the wing root $w$ in the extension. Both the source and the target wing then use
$w$, so the change of last axis has sign zero. These choices precede the choice
of $j$.

For a good $j$, let $C$ have identity block permutation and sign function
$\mathbf 1_{\{\beta(j)\}}$ with values in $\mathbb Z/2$. The lemmas
`block_signed` and `wing_signed` apply `BC.Coordinates.unique_signed` to the
widened block map and to the map on the finished cuts, respectively.
`Even.Chart.corresponds_of_bc` gives a signed permutation $a$ of the $m+1$
axes with `Even.Corresponds C 0 a`. The width equality in `ReflectionCoordinates`
now gives `OneReflectedBlock` for the dimension of the label at $j$.
The full orthogonal group clauses of `Even.actionStatement` give a rational
isometry $h$ whose matrix in this frame is the pinned matrix of $a$ and whose
conjugation on Levi coordinates acts by $C$.

## Comparing conjugations

Set $g=e(r_j)$. The lemma `reflected` checks the action of the reflection on
individual GL coordinates. At $j$ the good-type assumption identifies the pinned
GL twist with the given automorphism under $\varphi_j$. For $i\ne j$,
injectivity of $\beta$ gives $\beta(i)\ne\beta(j)$, so both signs are zero
even if the two labels coincide. The residual coordinate is unchanged.
The lemma `acts` uses the conjugation law of the lift and `SignedLifts` to
express this action as conjugation by $g$ on the given Levi section.

Every point of the connected Levi occurs in the chart. In block coordinates,
`specialEquiv` expresses each residual point using a special isometry. Applying
the section compatibility before and after the block action gives the same
conjugation as $h$, since `evenResidualAction` at zero is the identity. In wing
coordinates the section compatibility at residual input $1$ covers the entire
Levi. Thus in either case $gzg^{-1}=hzh^{-1}$ for every Levi element $z$.

## The left correction

The lemma `compare` applies `evenCentralizer` to $g^{-1}h$, which commutes
with the connected Levi. It has determinant one, and multiplicativity gives
$\det(hg^{-1})=\det(g^{-1}h)=1$. The lemma `shift` takes
$y_j=e^{-1}(hg^{-1})$. The component hypothesis on $e$ places $y_j$ in the
identity component, and $e(y_jr_j)=h$ gives the required matrix in the common
frame.
