# From the critical global pairs to connected characters

`Langlands.Endoscopy.Tempered.classicalWeak` proves
[`ClassicalWeakStatement`](ClassicalWeakStatement.md). The module also proves
the auxiliary lemma `proportional_target_smul`, which accounts for the
multiplier $u_0$ on the target test. The proof combines five results:
`criticalSum` ([`CriticalSumStatement`](CriticalSumStatement.md)),
`globalizedWeak` ([`GlobalizedWeakStatement`](GlobalizedWeakStatement.md)),
`packetSigns` ([`PacketSignsStatement`](PacketSignsStatement.md)),
`transportedAction` ([`TransportedActionStatement`](TransportedActionStatement.md))
and `selectedTrace` ([`SelectedTraceStatement`](SelectedTraceStatement.md)).

## Rescaling the target test

`proportional_target_smul` states: if $u_0\ne 0$ and the relation
$(f,h)\mapsto(f\text{ matches }u_0h)$ satisfies `Proportional` for the
distributions $O$, $S$ with scalar $e$, then the relation `matchTest` itself
satisfies `Proportional` for $O$, $S$ with scalar $u_0e$. Indeed, if $f$
matches $h$, then $f$ matches $u_0(u_0^{-1}h)$. The hypothesis at the pair
$(f,u_0^{-1}h)$ gives $S(u_0^{-1}h)=e\,O(f)$. Since $S$ is linear,
$S(h)=u_0S(u_0^{-1}h)=u_0e\,O(f)$.

## Isolating the packet component

On assembled data with finite and spectral tests, the hypothesis of the
statement supplies the pair data of `Signs.ArthurCase` or `Signs.MokCase`.
Together with `D.Inputs`, `criticalSum` turns it into the summed comparison
`D.comparison.Summed`. This is the global hypothesis of `globalizedWeak`. The
local hypothesis of `globalizedWeak` is obtained from the local hypothesis of
the statement by forgetting the target test map, its `StableBlocks` and its
matching condition. Then `globalizedWeak` gives packet tags $J_0$ compatible
with the standard row, a raw sign vector $a_0$ whose class sums are those of
the prescribed component, an index $i$ whose component reads
`Q.project a₀`, and `WeakWith` for the localized pair at $i$. The latter is
a nonzero scalar $e$ such that the stable term equals $e$ times the operator
term on all matching localized tests, and such that $e$ satisfies the
identity on the supported packet-table tests.

## Recovering the target model at the index

From `packetSigns` take the injective marking of the projected signs. For
every raw vector $a$ and occurrence vector $y$ with the class sums of $a$, the
marking sends `Q.project a` to the class of $y$. It sends `Q.project a₀` to the
class of the prescribed component. Injectivity therefore proves
`AtPacket` for `Q.project a₀` and the prescribed component. The operator and
semisimple squares of the localization and of the lifts rewrite both lifts
at $i$ to the component of $i$. By the identity from `globalizedWeak` this
component reads `Q.project a₀`. So both `AtPacket` hypotheses hold at $i$,
and the local hypothesis of the statement applies at $J_0$ and $i$. It gives
the source test map with `SourceAt`, a target test map $\chi$ with
`StableBlocks` for the grouped coefficients $m w_j$, and the implication that
$f$ matching $u_0h$ makes the images of $f$ and $h$ match at the
distinguished place.

## Computing the two distributions

The second part of `transportedAction`, applied to the isomorphism, measure
identity, model and averaging formula of `SourceAt`, gives `BlocksAt` for the
source test map. Now apply `selectedTrace` with the averaging automorphism,
the fixed inductions $Y_d$ and paired self-maps $T_d$, the resolution with
$n$ occurrences per tag, the target family and the map $\chi$. It gives
$a\ne 0$, $b\ne 0$ and a comparison implication. Apply this implication to
the relation $(f,h)\mapsto(f\text{ matches }u_0h)$ and to the scalar $e$ of
`WeakWith`. It gives `Proportional` for the scaled distributions $aO$, $bS$
with scalar $e$ and for $O$, $S$ with scalar $b^{-1}ea$.

`proportional_target_smul` converts both to `matchTest` with the scalars
$u_0e$ and $u_0(b^{-1}ea)$. The second scalar is nonzero since $u_0$, $b$, $e$
and $a$ are nonzero. The identity on the supported packet-table tests is the
one from `WeakWith` and keeps the scalar $e$.
