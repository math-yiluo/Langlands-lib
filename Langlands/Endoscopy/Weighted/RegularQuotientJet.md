# Lifting sufficiently close quotient points to regular vectors

Let $X$ be an integral toral vector regular in the ambient group. Write
$m$ for the order of the ambient Levi Weyl subgroup. For a desired depth
$n$ on the torus, `leviJetOrder` uses the quotient depth $m^2n$ from
`LeviInvariantJet.exists_weylPoint`. The condition `LeviJetDepth` asks that

* every ambient root value at $X$ have valuation less than $n$, and
* the product of the Levi root values have valuation less than $m^2n$.

`LeviJetDepth.eventually` proves this for all sufficiently large $n$.
Indeed the finite set of ambient root values and the Levi product are
nonzero, and $m^2n\ge n$. The bound refers only to the ambient vector,
root subset and valuation.

Use a chart for a reduced Levi datum with finite root set and finite free
lattices. Assume `Ngo.GoodCharacteristic` for its base over the finite
coefficient field, a separably closed valued extension, and invertibility
of the ambient Weyl group order there.

Given a quotient point $a$ congruent to the image of $X$ to depth $m^2n$,
its discriminant cannot vanish by the product bound. Lift $a$ to $Z$ using
`LeviQuotientLift`. The jet criterion in `LeviQuotientChart` gives the
bound on all ambient Levi invariants. Their values at $Z$ are integral by
congruence, so `toralValue_integral_iff` proves integrality of $Z$. The
invariant jet estimate gives a Weyl translate $Y$ of $Z$ with
$v(Y(\chi)-X(\chi))\ge n$ for all characters $\chi$. Any competing
lift belongs to the same orbit. The ambient root bound and
`RootJetDepth.unique` therefore give uniqueness.

`existsUnique_nearby_generators` applies this argument when the bounds
are supplied only on a system of homogeneous generators, by `GeneratorJet`.
It also records integrality of $Y$ by the valuation inequality and ambient
regularity by preservation of each root valuation. No assumption of
regularity on the reduction of $X$ or $a$ enters the proof.
