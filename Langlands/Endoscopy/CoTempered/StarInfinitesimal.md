# The infinitesimal parameter of the original inducing member

The restriction in Lemma 1.7.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, [Local intertwining relations and co-tempered A-packets of classical groups](https://arxiv.org/abs/2410.13504v3),
evaluates the Deligne factor at the norm diagonal. For the associated
parameter of an Arthur representation this also evaluates the Arthur
factor at that diagonal. The two residual parameters of Corollary 6.5.2
(pp. 118–119) are the associated parameter of the inducing packet and
the ordinary parameter of the inducing representation. The comparison
here is an input to the gamma calculations of §7.

`StarCuspidalTrace` records three compatibility hypotheses for a function
of an irreducible class and a Weil element. It is unchanged by Aubert
duality. On a tempered packet it equals the trace of the parameter at
the two equal diagonals. On an irreducible quotient of a parabolic
induction it is the trace for the residual class plus `StarPlace.increment`,
the sum of diagonal traces of all the GL segments and their opposite
blocks. These hypotheses express the trace information required from
cuspidal support. The structure does not construct a cuspidal support map.

`StarInfinitesimalStatement` applies to a marked summand in the domain of
the common field, with an assigned Aubert row at the inducing key. Given
this trace for the same duality and segments, and complete reducibility
of local parameters, the two restrictions to the Weil group are conjugate
by a single matrix. No restriction on the parity of the marked block is
needed for this implication.
