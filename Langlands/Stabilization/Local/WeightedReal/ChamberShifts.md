# From regular chamber operators to shifts at arbitrary base points

`ChamberShiftsStatement` is a derived analytic criterion for the normalized
operators in Waldspurger, *La formule des traces locale tordue*, §2.7,
and Arthur, *Canonical normalization of weighted characters and a transfer
conjecture*, §2, especially Proposition 2.3. It supplies the projected
shift hypothesis of `HasContinuedTraces` when the specified set of vectors
is the smooth subspace. It does not assert existence of normalizing factors
or meromorphic continuation for a particular group.

## Inputs

A group acts linearly on a complex Hilbert space $V$. Its finite vectors
$F$ are dense and semisimple. Their canonical isotypic projections $p_i$
form an `IsBlockFamily` with continuous extensions $\ell_i$ on $V$ taking
values in $H_i=\operatorname{im} p_i$. Set $j(x)=i e(x)$ for the real
coordinates $e$ on the spectral parameter space. The open dense set $D$
in $\mathbb C^n$ is the complement of a locally finite union of zero sets
of entire functions. Write $U=j^{-1}(D)$.

For each chamber $S$ we have unitary operators $T_S(x)$ commuting with the
group on $U$. The transitions between adjacent chambers depend on the
single associated coordinate there, in the sense of `TransitionsOn`.
Values of these unitaries outside $U$ are immaterial. For each $v$ in
$F$ or the specified set $A$ a weakly meromorphic vector $G_{v,S}$,
holomorphic on $D$, takes values in a topological module $Y_S$. There is
a fixed continuous linear map $L_S:Y_S\to V$ with
$L_S G_{v,S}(j(x))=T_S(x)v$ on $U$. For finite vectors all continuous
linear forms on these realized vectors have root hyperplane poles in
the given nonzero real directions, as in `HasRootHyperplanePoles`.

## Conclusion

There are strongly continuous unitaries $W_S$ with strongly continuous
inverses agreeing with $T_S$ on $U$. Their orbits on $F$ are real analytic.
The block unitaries $N_{i,S}$ have real analytic orbits and rank-one
transitions, and $\ell_i W_S(x)=N_{i,S}(x)\ell_i$.
For every base point $x$, including points off $U$, take the fixed return
map $P_S=W_S(x)^{-1} L_S$. Each $v\in A$ satisfies `IsMeromorphicShift`.
In particular for every block and chamber and all sufficiently small
$\Lambda$ with $j(x)+j(\Lambda)\in D$,
$$
 N_{i,S}(x)\ell_i P_S G_{v,S}(j(x)+j(\Lambda))
 =N_{i,S}(x+\Lambda)\ell_i v.
$$
The statement uses the same divisor set in all chambers and the identity
complex coordinate change. No value of the meromorphic vector at an
excluded parameter is used in this equality.
