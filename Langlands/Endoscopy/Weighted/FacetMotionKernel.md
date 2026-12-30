# The constrained fibre as a coset

The set `M.directionKernel t a` consists of geometric points which reduce to
one after conjugation by the shift $a$ and centralize every cocharacter fixed
by transport. For two elements $x,y$ with the same shifted reduction, the
quotient of the corresponding integral sections has generic point

$$ (bxa^{-1})^{-1}(bya^{-1})=a(x^{-1}y)a^{-1}. $$

Its reduction is one. Conversely multiplication of an integral section by
such a section preserves its reduction.

Suppose `t.DirectionRelation L`. Both entries of every pair of $L$ are
integral cocharacters fixed by the weight action of $t$, and every fixed
cocharacter occurs both as a source and as a target. To transport a pair is
to conjugate the source to the target at every nonzero scalar in the
separable closure. If $x$ and $y$ both transport all the pairs, $x^{-1}y$
centralizes every prescribed source, hence every fixed cocharacter by forward
coverage. Conversely, if $x$ transports the pairs and $x^{-1}y$ centralizes
every fixed cocharacter, it centralizes each prescribed source by fixedness,
so $y$ also transports all the pairs. This proves `same_motion_iff`.

Assume `OriginRestrictionStatement`. Lift the two shifts through the torus
of the smaller chart. Reduction after shifting is then detected in the
smaller chart by applying restriction at the origin. The special inclusion
is a monomorphism, so any one point $x$ of the original fibre determines the
common smaller reduction uniquely. The entire fibre is the left coset of
`directionKernel` represented by $x$.

`DirectionKernelParametersStatement` is an internal parameter assertion about
this coset in just one chart.
Assume `WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N`.
The generic chart $C$ realizes $t$ and has maximal apartment. It and the
rational special chart $S$ are normalized by the same words $W$. Fix an
origin model $M$ relating these charts. Take tame positions $v,w$ of $t$
with `t.FixedDirection (w - v)`, so the displacement is invariant on the
whole character lattice. The two `FullShift` points $a,b$ evaluate on every
character $\chi$ to the chosen tame powers with exponents $v(\chi)$ and
$w(\chi)$ respectively. For any special point $z$ and relation satisfying
`t.DirectionRelation L`, take $x$ in the shifted fibre over $z$ transporting
all pairs of $L$. If the whole coset $x\,M.\mathrm{directionKernel}(t,a)$
is Galois stable, the assertion asks for `OriginFibre.TameParameters` on it.
The theorem
`motionTameParameters_of_directionKernel` reduces the corresponding question
for nested charts to this assertion and the restriction hypothesis. The
character values of both shifts agree by the torus lifting property, and
position and invariance descend by restriction of the transport.
