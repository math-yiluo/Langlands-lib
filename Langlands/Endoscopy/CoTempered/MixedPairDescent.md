# Arthur's descent from an induced representation with tempered blocks

`ArthurNormalized.eq_of_isArthurDescent_induced` identifies an operator characterized by
Arthur's descent with Arthur's normalized action. Its source of descent is an induced
representation whose exponents are only weakly decreasing. Weakly decreasing exponents
are what the strings model of
[`TwistedGL.NormalizedArthurStatement`](../TwistedGL/NormalizedArthurStatement.md)
supplies.

## Statement

Let `r : ArthurNormalized σ hσ ψ W act` with $W$ irreducible of rank $n>0$. Let
$I = I(\pi, s)$ be induced from irreducible tempered blocks $\pi$ whose parameters $s$
have weakly decreasing real parts. Let $d: I\to Y$ be a surjective intertwining map and
$\kappa: Y\cong W$. If an automorphism $A$ of $Y$ is Arthur's descent
([`TwistedGL.IsArthurDescent`](../TwistedGL/StandardDescent.md)) for every
Whittaker-normalized twist of $I$, then $\kappa(A y) = \mathrm{act}(\kappa y)$ for every
$y$.

## Proof

`TwistedGL.StandardEndomorphism.exists_standardModule_iso` gives a tempered Langlands
datum $e$ and an isomorphism of $I$ with the standard module of $e$; this merges blocks
with equal exponents. The composite of $\kappa$, $d$ and the inverse of this isomorphism
is a surjection from the standard module of $e$ onto the irreducible $W$. So $W$ is the
Langlands quotient of $e$. By `nonempty_equiv_standardModule` in
[`MixedPairStandard`](MixedPairStandard.md), the standard module of $e$ is isomorphic to
the model of `r`. Hence $I$ is isomorphic to the model, and `eq_of_isArthurDescent` in
the same module gives the conclusion.
