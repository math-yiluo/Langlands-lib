# Torus restriction under local duality

`Langlands.Endoscopy.LocalDuality.torusRestrictionReduction` proves
[`TorusRestrictionReductionStatement`](TorusRestriction.md). It assumes
`TorusDualityStatement`, `ReductiveDualityStatement`,
`TorusFundamentalStatement` and `ReductiveInvariant`. The first two give the
local duality assertions at $T$ and $G$ directly. The proof compares the
maps for an arbitrary morphism $i:T\to G$ from a torus to a quasi-split
group over a nonarchimedean local field $F$.

## Restriction and components

Fix a separable closure $K$ with Galois group $\Gamma$. Write
$f:X_*(T_K)\to\pi_1(G)$ for `torusFundamentalMap`, the composite through
$\pi_1(T)$. Restriction $r$ on fixed dual points sends $\kappa$ to
$\kappa\circ f$. Its coordinate at $\nu$ is evaluation at $f(\nu)$, so
[`continuous_fixedDualPullback`](FixedDualPullbackContinuity.md) follows
from the induced topology on
[fixed points](Components.md). Continuity and preservation of the identity
send the identity component into the identity component. Thus
`QuotientGroup.map` gives a homomorphism $p$ with
$p([\kappa])=[r(\kappa)]$. This equation determines $p$ because every
component has a representative.

When $i$ exhibits a maximal torus, `torusFundamentalMap_surjective` replaces
the torus and inclusion of the chosen presentation of $G$ by $T$ and $i$,
keeping its derived cover. Apply the factorization formula of
[`TorusFundamentalStatement`](FundamentalClasses.md) to the identity of $T$
in this presentation. It expresses $f$ as the quotient projection followed
by the comparison to the chosen presentation. The projection is surjective
and `algebraicFundamentalGroupComparison` gives bijectivity of the
comparison. Surjectivity of $f$ makes $r$ injective by evaluation on
preimages. This injectivity assertion concerns fixed points only.

## Class maps and evaluation

Let $d_T$ be the normalized torus class isomorphism and $d$ any normalized
reductive class bijection. Write $A(M)=(M_\Gamma)_{\mathrm{tors}}$ and
$A(f)$ for the map on these torsion subgroups. The lemma `classMap_torus`
proves

$$
 d(i_*x) = A(f)(d_T(x)).
$$

Indeed, torus normalization in `ReductiveInvariant` gives the invariant of
$x$ in $A(\pi_1(T))$ via `torusToReductive`. Naturality pushes it forward
via `reductiveClassesMap` for $i$. Uniqueness of the invariant at $i_*x$
identifies the result with $d(i_*x)$. Both maps on torsion and $d_T$ are
multiplicative. Since $d$ transports the group law to $H^1(F,G)$, applying
its injectivity gives multiplicativity of $i_*$ for the original torus
cohomology law.

For a fixed character $\kappa$, write $\bar\kappa$ for its descent to
coinvariants. `torsionRestriction_fixedDualPullback` lifts the underlying
coinvariant of $t$ to a representative $\nu$. Both evaluations then give
$\kappa(f(\nu))$. The representative itself need not be torsion.
`torsionMap_comp` identifies $A(f)$ with the composite used above by
`Coinvariants.map_comp`. Together these give `restriction_eval`.

Finally, represent $c$ by $\kappa$. The two torus normalizations
`IsTorusDuality` and `IsTorusClassMap` specify the same `HasTorusValue`
relation. Using this at $r(\kappa)$ and the defining evaluation formula
of `IsReductiveDuality` at $\kappa$ yields

$$
 e_T(p(c))(x)
 = \overline{r(\kappa)}(d_T(x))
 = \bar\kappa(A(f)(d_T(x)))
 = \bar\kappa(d(i_*x))
 = e_G(c)(i_*x).
$$
