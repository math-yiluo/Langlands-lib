# The pair module on relative cohomology of representative functions

The construction is modeled on Wallach, *Real Reductive Groups I* (1988),
§6.2, pp. 175–180. For a representation $\rho$ of the complex Lie algebra
$\mathfrak g$ on $V$, write $F(V)$ for `Zuckerman.functions R V`. Given a
Lie subalgebra $\mathfrak t\subseteq\mathfrak k$ and $q\geq 0$,
`Zuckerman.pairModule` equips
$$
 H^q(\mathfrak k,\mathfrak t; F(V))
$$
with the structure of a module for `R.harishChandraPair`. The coefficient
action of $\mathfrak k$ in this cohomology is `diagonal`, the sum of the left
differential and the pointwise action on values. The pair acts by right
translation and `twisted`, the Lie action given at $k$ by
$X\mapsto\rho(\operatorname{Ad}(k)X)$. Relativity is imposed at the Lie
algebra level. The construction alone gives no assertion of nonvanishing,
irreducibility or admissibility.

## Proof of descent

For general Lie modules, postcomposition by an intertwiner preserves the two
relative cochain conditions and commutes with the differential, by expanding
its formula. `onCocycles` therefore maps cocycles to cocycles and coboundaries
to coboundaries, and `onCohomology` is the resulting quotient map. Applying
this construction to each element of a commuting group or Lie action gives
`inducedGroup` and `inducedLie`. The action and covariance identities follow
by evaluating on cocycle representatives.

For `isGKModule_induced`, evaluate a cocycle on all tuples from a finite basis
of the Lie algebra on which cochains are evaluated. This embeds the cocycles
in a finite product of the coefficient module. Choose a linear left inverse
and compose it with projection to cohomology. The orbit of a class is then
the image under this fixed map of the product orbit of the evaluated cocycle.
The same formula holds for Lie actions. Local finiteness follows by bounding
the orbit span by a linear image of a finite-dimensional span. Composing a
functional on cohomology with the fixed map transfers continuity and tested
derivatives from `IsGKModule.pi`.

Apply this to `rightModule` on $F(V)$. Both the right differential and the
restriction of `twisted` commute with `diagonal`, so both preserve cocycles.
`ZuckermanInsertion` shows that their difference applied to any cocycle is a
coboundary, yielding `lieAction_compact`. Every tangent vector in the pair
lies in $\mathfrak k$, so this proves the required derivative law. Covariance
of the full Lie action follows from `rightAction_twisted`.
