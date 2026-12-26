# The reduced discriminant detects regular reduction

Fix the first cover chart with coordinate ring $A$ and a section tuple
$x$. The element `chartDiscriminant` of $A$ evaluates the reduced
discriminant on the components of $x$ in this chart. For a finite lift in
$T$ and a prime $q$ in the integral closure of $A$ in $T$, write
$p$ for `chartContraction q`, the inverse image of $q$ in $A$.

`FiniteLift.regular_iff_discriminant` gives the equivalence

$$
  \text{regular reduction at } q
    \quad\Longleftrightarrow\quad
  \text{the reduced discriminant of }x\text{ is outside }p.
$$

Indeed, in the domain $A/p$ the reduced and ambient discriminants have
the same nonvanishing locus by `aeval_reducedDiscriminant_ne_zero_iff`.
The ambient discriminant maps in $T$ to the product of all root values by
`aeval_ambientDiscriminant` and the generic image identity. All factors
are integral, so the equality holds in the integral closure by injectivity
into $T$. The product avoids $q$ exactly when each root value does, and
`reductionAt_regular_iff` identifies this with regular reduction.

`FiniteLift.inertia_of_discriminant` applies the regular reduction inertia
theorem over the cover field, assuming invertibility of the ambient Weyl
order in the constant field.
