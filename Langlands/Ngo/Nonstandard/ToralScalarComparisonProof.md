# Change of coefficients in the paired toral comparison

`Langlands.Ngo.Nonstandard.toralScalarComparison` proves
[`ToralScalarComparisonStatement`](ToralNaturality.md) for the given
comparisons over $R$ and $S$. Write $P_{B,R}$ for the algebra of toral
functions and $\ell_{B,R}(x)$ for the linear form of a character $x$.

## Testing on the intersection

Let $m_2$ be the [index](CharacterLattices.md) of the intersection in
$\psi^*X_B$. For each $x\in X_B$, `AddSubgroup.nsmul_relIndex_mem`
puts $m_2\psi^*x$ in $X_A$. Thus $\psi^*(m_2 x)=y$ for some integral
character $y$ of $A$, with the equality taken in the rational character
space of $A$.

`toralAlgHom_ext_of_intersection` compares two $R$-algebra maps
$f,g:P_{B,R}\to D$ when $m_2$ is a unit in $D$. If they agree on forms of
characters with integral pullback, they agree on $\ell_{B,R}(m_2x)$.
Additivity of the tensor generator, the symmetric algebra inclusion and
the two maps gives
$$
 m_2 f(\ell_{B,R}(x))=m_2 g(\ell_{B,R}(x)).
$$
Cancel in $D$ and apply `toralAlgHom_ext` to the resulting equality on all
character forms.

## The two squares

The composites $p_A t_R$ and $t_S p_B$ of the given comparisons and
[coefficient maps](../ToralScalarExtension.md) are $R$-algebra maps to
$P_{A,S}$, where $R$ acts through $S$. The unit hypothesis in $S$ passes
to this target. When $\psi^*x=y$ is integral, `IdentifiesLinear` over each
ring and `toralScalarMap_linear` give the same value $\ell_{A,S}(y)$ for
both composites on $\ell_{B,R}(x)$. The intersection test proves equality.

For an invariant function, include both values in $P_{A,S}$.
`RestrictsToInvariants` on each side and the definition of
`invariantScalarMap` reduce the equality to the first square evaluated on
the underlying function. Injectivity of the inclusion finishes the proof.
This uses neither flatness of $S$ over $R$ nor a unit condition on the Weyl
group order.
