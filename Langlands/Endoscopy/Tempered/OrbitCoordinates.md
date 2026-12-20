# Changing coordinates in a weighted orbital sum

This is an auxiliary geometric comparison for the localized test functions of `SimultaneousTestsStatement`. Its application is to the matching orbital integrals used in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §D.2, pp. 181–182.

Let $e:G\to G'$ be a topological group isomorphism carrying the ambient Haar measure to the chosen measure on $G'$. For representatives $\delta$ and $\gamma$, `Orbits.SameClass` requires $\gamma=x^{-1}e(\delta)x$ and requires that the centralizer measure at $\gamma$ be the pushforward from $\delta$ under $h\mapsto x^{-1}e(h)x$. Both orbital measures are compatible with their respective ambient and centralizer measures.

`SameClass.integral` first transports the compatible quotient measure along $e$ and then changes the orbit representative by left translation by $x^{-1}$ on the coset space. The two resulting ambient and centralizer measures agree with the prescribed ones. Uniqueness of compatible quotient measures, applied with both scaling constants equal to one, identifies the transported measure with the one at $\gamma$. The two changes of variables therefore give

$$
 O_\delta(\varphi\circ e)=O_\gamma(\varphi).
$$

`Orbits.Coordinates` specifies a bijection of the two finite index sets preserving the weights and satisfying `SameClass` term by term. Reindexing proves `Coordinates.raw_comp` for the two weighted sums. This includes the empty sum. The raw formula uses the total Bochner integral on arbitrary functions. Integrability is needed separately to use additivity outside the realized test space. Neither a bijection of rational classes nor invariance of the transfer factors is asserted without hypotheses.
