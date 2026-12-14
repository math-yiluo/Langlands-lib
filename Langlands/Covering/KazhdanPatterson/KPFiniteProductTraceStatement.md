# Finite products of local characters and an archimedean trace

`KPFiniteProductTraceStatement` concerns commuting actions $σ$ of $H$ and $π$ of $G$ on a complex Hilbert space $E$, jointly irreducible for closed invariant subspaces. Both preserve norms. The irreducible unitary representation $τ$ of $H$ on $F$ has a nonzero bounded intertwiner $j$ into $σ$.

For each member $v$ of a finite type $S$, take a second countable Hausdorff locally profinite group $D_v$ with Borel structure and Haar measure $μ_v$, a homomorphism $ι_v:D_v\to G$ and an irreducible admissible representation $ρ_v$. The local actions $π\circ ι_v$ are strongly continuous, commute across distinct places and satisfy `OccurrencesSeparate` for the supplied representations. Let $l$ be the list given by `Finset.univ.toList`.

Assume a nonzero bounded idempotent $P$ commutes with $σ$ and each local action. For each $g\in G$ assume there are $y_v\in D_v$ and $c\in\mathbb C$ with

$$Pπ(g)P=c\Big(\prod_{v\in l}π(ι_v(y_v))\Big)P.$$

Take a bounded $X$ on $E$ commuting with $π$ and $P$, and a trace-class $Y$ on $F$ such that $Xj=jY$. For local Schwartz–Bruhat tests $f_v$, let $Z$ be the product of the local operators associated to $ρ_v(f_v)$ using `RestrictedTensor.localProd`, followed on the right by $XP$. Then $Z$ is trace class and

$$\operatorname{tr}(Z)=\Big(\prod_{v\in S}\Theta_{ρ_v,μ_v}(f_v)\Big)\operatorname{tr}(Y).$$

## Origin

The formula adapts the finite list argument of `Langlands.TraceFormula.RestrictedTensor.Trace` to a commuting action with a separate archimedean occurrence. In the intended application $P$ imposes level outside the chosen places. The statement assumes its compression property and only concerns operators. It does not assert a global integration formula.
