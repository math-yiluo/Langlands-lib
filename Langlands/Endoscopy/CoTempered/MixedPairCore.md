# The twisted value on unitary row quotients of strings is Arthur's action

`twistedValue_eq_arthur` is AGIKMS Theorem 1.9.1 (Arthur, Theorem 2.5.3) in the strings
model, for a general block shape $D$. AGIKMS, arXiv 2410.13504, §1.9 states that
Arthur's normalized action on an irreducible induced representation of Arthur type is
the twisted normalized intertwining operator composed with Arthur's actions on the
factors.

## Statement

Work over the $p$-adic field $E$ with the pinned twist $\theta$ given by $\sigma$, a
$\sigma$-invariant additive character $\psi_W$ and a self-dual measure $\nu$. Let $D$ be
a block shape of rank $N>0$ with positive block sizes, and let $w$ undo the reversal of
the blocks: $\operatorname{rev}(w^{-1}i) = i$. Let $A$ be strings on $D$ with discrete
series $\tau$, and let $J_0$ be unitary irreducible quotients of the rows of weight
blocks (`UnitaryRowQuotients`). Suppose each $J_{0,i}$ carries a $\theta$-twisted
automorphism `act i` with Arthur's normalization `r i`, and that block equivalences
$e_i: J_{0,i}\circ\theta\cong J_{0,i}$ have the same underlying maps as `act i`. Let
$W$ be irreducible with Arthur's normalized action `actW`, and let
$\iota: W\cong I(J_0, s)$ with $s = 0$. Then:

1. some $U$ is a twisted value `TwistedGL.IsTwistedValue` for $J_0$, $e$, $w$ at $s$;
2. every such $U$ satisfies $U(\iota x) = \iota(\mathrm{actW}\,x)$.

The exponent is a variable $s$ with the hypothesis $s = 0$ because the two-block
application writes the exponent as `![0, 0]`, which is equal but not definitionally
equal to $0$.

## Proof

1. `hasTwistedLeviMatch_of_equivalences` ([`MixedPairMatch`](MixedPairMatch.md))
   gives the twisted Levi match of $J_0$ for $w$. With the unitary row quotients, this
   is the hypothesis of `TwistedGL.normalizedArthur`. That theorem supplies regular row
   families $Q$ and a reordering value $R$. For the realization $J$ = `rowImages` of
   the row quotients, with row maps $q$ = `imageRowMaps`, it gives four facts: the
   Langlands projection $d$ = `langlandsProjection` is a standard projection, matched
   rows exist, normalized block equivalences exist, and for each of these the
   comparison `AgreesWithArthur`.
2. The matched blocks are $J\circ\theta$. The second component of `IsMatchedRows`
   and `thetaBlocks_permuted_heq` ([`MixedPairTransport`](MixedPairTransport.md)) give
   two heterogeneous equalities, and these combine to an equality.
3. `TwistedGL.stringProjection` gives strictly decreasing row weights, weakly
   decreasing real parts of the exponents in the second order, and tempered rows.
   `TwistedGL.langlandsProjectionOrderedRows` then gives isomorphisms
   $\varphi_i: J_i\cong J_{0,i}$.
4. `exists_isNormalizedLeviQuotient` ([`MixedPairRowLift`](MixedPairRowLift.md))
   gives $\beta_i$ with $\varphi_i\circ\beta_i = \mathrm{act}_i\circ\varphi_i$ for which
   the Levi identification of the row quotients is Whittaker normalized. By
   `AgreesWithArthur`, the twisted value $V$ for $J$ with block equivalences
   `twistEquiv (J i) (β i)` exists and is unique. For every Whittaker twist of the
   induced representation $I$ of the second order, $V$ is Arthur's descent.
5. Existence: `isTwistedValue_transport` along $\varphi$ carries $V$ to a twisted value
   $\Phi V\Phi^{-1}$ for $J_0$ and $e$, where $\Phi = I(\varphi, 0)$.
6. Every value: let $U$ be a twisted value for $J_0$ and $e$. Transport along
   $\varphi^{-1}$ gives a twisted value $\Phi' U\Phi'^{-1}$ for $J$, where
   $\Phi' = I(\varphi^{-1}, 0)$. By uniqueness this equals $V$. The blocks of $I$ are the
   tempered rows, and the real parts of its exponents decrease weakly. So
   `eq_of_isArthurDescent_induced` ([`MixedPairDescent`](MixedPairDescent.md)) applies
   with the surjection $d$ and $\kappa = \iota^{-1}\circ\Phi'^{-1}$. It gives
   $\kappa(V y) = \mathrm{actW}(\kappa y)$. Evaluating at $y = \Phi'(\iota x)$ gives
   $\iota^{-1}(U(\iota x)) = \mathrm{actW}\,x$.
