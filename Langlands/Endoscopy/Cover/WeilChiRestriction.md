# Restriction of Weil χ-data in the classical embedding

The χ-data used in Langlands–Shelstad, *On the definition of transfer factors*,
§§2.5–2.6 are characters on the root stabilizers. A function defined on all
of the Weil group represents each character in `IsChiEmbedding`. The following
consequences of the formulas in `TransferFactor.ChiEmbedding` explain why arbitrary
extensions off the stabilizers cause no ambiguity.

Suppose two families of functions agree on $W_{+\alpha}$ for every root $\alpha$.
For fixed representatives, `IsChiChoice.chiCochain_eqOn` gives equality at every
Weil element and for every gauge. Indeed, the transversal of $W_{\pm\alpha}$
in $W$ gives a coset cocycle $u$ in $W_{\pm\alpha}$. The second transversal
contains $v_0$ and lies in $W_{\pm\alpha}$. Thus $v_0u$ belongs to that subgroup
and the second coset cocycle lies in $W_{+\alpha}$. Each character evaluation
agrees. The gauge factor is independent of the characters.

For a Galois root pairing the four identities of `IsWeilChiDatum` transfer as
well. The opposite root exists by reflection, the action carries roots to roots
and conjugates their stabilizers, and an element interchanging the two signs
has square in the stabilizer. The multiplicativity identity uses closure under
products. `IsChiEmbedding.congr_on_stabilizers` now uses precisely the original
transversals, Weyl elements, Tits representatives and matrix function.

In the setting of LS §3.5, `IsRootSubpairing.pairingRootFinset_subset` lets us
use these equalities also for the roots of the endoscopic group.
`IsDeltaIIITwoCocycle.congr_on_stabilizers` retains both original matrices and
the equality relating them. `IsDeltaIIITwoValue.congr_on_stabilizers` retains the
same cocycle, pairing, point and value. These statements concern each admitted
witness individually and do not assert existence or uniqueness of a value.
