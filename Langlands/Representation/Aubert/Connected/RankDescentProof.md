# Unique extension of comparisons on connected support strata

`Langlands.Aubert.General.RationalPointFamily.Connected.rankDescent` proves
[`RankDescentStatement`](RankDescent.md). Let $j_t:A_t\to C$ include the
[rank category](Rank.md) of support size $t$ into finite-length smooth
representations of the rational points. Let $I_t\dashv R_t$ be the given
adjunction with $R_t$ faithful. We write composition right to left.

Given $\gamma_t:Fj_t I_t\simeq Ej_t I_t$, the test for unique extension
is that for every $t$ and every $f:I_tY\to I_tW$ in $A_t$,

$$
\gamma_{t,W}\circ F(j_t f) = E(j_t f)\circ\gamma_{t,Y}.
$$

This includes morphisms that need not have the form $I_t(g)$. The test
isolates the lifting step motivated by Cheng–Kaletha, *The Aubert and
Bernstein involutions for disconnected groups*, §2.6 and the proof of
Proposition 3.8.3, as detailed in the [statement](RankDescent.md#origin).

## Extension on one rank

Write $s$ for the inclusion of $C$ into all smooth representations.
`rationalFiniteRank_preservesFiniteColimits` applies to $s j_t$.
Since $s$ is fully faithful, it reflects colimits, so $j_t$ preserves
finite colimits. Thus $Fj_t$ and $Ej_t$ preserve coequalizers. In the
abelian category $A_t$ every epimorphism is regular. These facts and
faithfulness of $R_t$ allow the second equivalence of
[`counitDescent`](../../../CategoryTheory/CounitDescentProof.md) to be
applied to the displayed test. It gives a unique $a_t:Fj_t\simeq Ej_t$
with $a_t I_t=\gamma_t$.

## Gluing and uniqueness

For the additive functors $F,E$ with preadditive target,
[`rationalGlueRankIsos`](../General/RationalRankGluing.md) glues the
$a_t$ to $\beta:F\simeq E$. By `rationalGlueRankIsos_restrict`,
$\beta j_t=a_t$, hence $\beta j_t I_t=\gamma_t$. If $\delta$ also
extends the prescribed comparisons, uniqueness on $A_t$ gives
$\delta j_t=a_t=\beta j_t$. Applying `rationalRankNatTrans_ext` to
the forward maps and then `Iso.ext` gives $\delta=\beta$.

Conversely, for any extension $\beta$, substitute $\beta j_t I_t$ for
$\gamma_t$ in the test. The resulting equation is naturality of the
forward map of $\beta$ at $j_t f$.
