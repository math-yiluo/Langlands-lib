# Proof of the comparison over a product of fields

The theorem `Langlands.GroupScheme.Loop.sequenceLoops` proves
`SequenceLoopsStatement`. Write $R=\prod_{i\in\mathbb N} K$.

The coefficient projections give a ring isomorphism
$R[[t]]\simeq\prod_i K[[t]]$. Its inverse sends a sequence of series
$(a_i)$ to the series whose coefficient of degree $n$ is the sequence
of coefficients of degree $n$ of the $a_i$. For an affine scheme $Y$,
apply this inverse to the product of the coordinate ring maps to assemble
any sequence of $K[[t]]$-points into an $R[[t]]$-point. Injectivity on
series makes that point unique. Applying this to the group scheme and
checking the structure morphism by uniqueness proves surjectivity on
positive loops.

The disc torsor of a framed class is affine because the disc and the
structure group over it are affine. For each projection, the field comparison
`fieldCosetComparison` and the image criterion `cosetImage` give a section
of the pulled back torsor. Compose these sections with the first pullback
projections and assemble the resulting maps to the original torsor.
The section equation holds on every coordinate, hence on the disc over $R$.
Now `cosetImage` gives both surjectivity and injectivity on loop cosets.

The projections on Laurent series are jointly injective by coefficients.
For two morphisms to a separated scheme over the disc, the equalizer is a
closed subscheme of $\operatorname{Spec}R((t))$. If the morphisms agree at
each projection, every $\operatorname{Spec}K((t))$ in the family factors
through the equalizer. Its coordinate ring map must therefore be injective.
Thus the closed immersion is scheme-theoretically dominant and is an
isomorphism, proving equality. This argument needs no uniform bound on the
pole orders of an arbitrary sequence of Laurent series.
