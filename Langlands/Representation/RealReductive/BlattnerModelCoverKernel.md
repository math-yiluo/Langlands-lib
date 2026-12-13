# The covering kernel on a Blattner model

Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 9.20, printed pp. 310–311, provides the context for passing from a covering group to the original group. Here the algebraic input is a Blattner model on a connected covering group at a pulled-back regular parameter. The parameter must be regular and Harish-Chandra integral on both groups. The restriction `compactProjection` to maximal compact subgroups is surjective because the maximal compact upstairs is the full inverse image.

Write $P$ for the positive roots determined by the parameter $\lambda$ downstairs and $C$ for their compact subset. The weight
$$b=\lambda+\rho(P)-2\rho(C)$$
is dominant integral for the compact group downstairs by the compact Cartan lowest weight dominance theorem. Pullback carries both positive sets to the corresponding sets upstairs and commutes with the finite half sums. Thus `blattnerBottomWeight` gives a one-dimensional highest weight space upstairs at the pullback of $b$. Choose a nonzero vector in this space.

For a compact Lie algebra element $Z$ acting on a vector $x$ by a scalar $a$, test the orbit of $x$ along $\exp(tZ)$ by any linear functional. Translating the derivative at zero by the one-parameter group law gives $f'(t)=a f(t)$. Multiplication by $\exp(-ta)$ gives a constant function. Separation by the algebraic dual then computes the action of $\exp Z$ on $x$ as multiplication by $\exp a$.

Every kernel element is central, hence belongs to the compact Cartan of the connected covering group and is an exponential there. Its image is the identity downstairs, so the character with differential $b$ gives scalar one in the preceding calculation. The fixed space of this element contains the chosen vector. Centrality makes this space stable under the compact group and triviality of the adjoint action makes it stable under the Lie algebra. Irreducibility proves that the element acts identically. This gives `kernel_fixes_blattnerModel`.
