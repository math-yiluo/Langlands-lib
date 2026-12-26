# Central multiples of local heights

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3, printed
pp. 56–57, uses the unitary central character of the local representation
in reducing the unnumbered elliptic expansion on p. 57 to tempered terms.
This module verifies the arithmetic input of `rapid_unitary` for heights
obtained from rational character valuations over a nonarchimedean local
field $F$.

For a connected reductive group $M$, let $v$ denote the projection of
$M(F)$ onto its actual image under the simultaneous integer valuations
of all $F$-rational characters. `central_valuation_power` gives a uniform
integer $n>0$ such that for every $g$ there is a central $z$ with
$v(z)=v(g)^n$, writing the valuation image multiplicatively. Indeed,
`exists_isSplitComponent` gives a split component $i:A\to M$.
Restriction of rational characters along $i$ is injective by
`centralSplitTorusCharacter` and
`characterRestrict_injective_of_centralSplitTorusCharacter`. Its range
has finite index $n$ by `IsSplitComponent.finiteIndex_range_characterRestrict`.
`RenardCartan.pow_index_mem_splitValuationImage` then gives $t\in A(F)$
with the required valuation for $z=i(t)$. Centrality follows from
`IsCentral.map_mem_center`. The equality concerns valuations only.

`valuationChart` uses an additive map $L$ out of the valuation image
and an origin $o$. The height is $o+L(v(g))$ in additive notation.
Local constancy follows from the open common norm kernel. The coordinate
map can include projection to a quotient, and any normalization of the
logarithm must be included in $L$. `valuationChart_central` takes the
preceding power relation through $L$ for the linear part of this chart.

`rapid_rational_unitary` applies `rapid_unitary` with this relation.
For a height valued in an additive subgroup of a finite-dimensional real
normed space, it gives rapid decay of the trace on compact height slices
of an almost compact representative. It retains the virtual character
expansion, the compatible locally constant height on class parameters,
and the cuspidality and Schwartz hypotheses on the orbital class.
