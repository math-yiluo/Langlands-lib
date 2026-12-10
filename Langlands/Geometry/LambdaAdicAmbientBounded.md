# Bounded constructibility of lisse realizations

The theorem `ambientBounded` proves `AmbientBoundedStatement`. For a lisse
reduction system on a separated finite-type scheme in the stated setting,
the rational pro-étale realization belongs to `ProEtale.boundedConstructible`.

The proof first shows that the integral limit is locally finite free. The
compatible trivialization of the system supplies a pro-étale cover by charts
on which the lifted tower is isomorphic to a standard free quotient tower.
The chart maps are weakly étale, so their pullbacks preserve the inverse
limit. Integral coefficient extension commutes with these pullbacks.
Consequently, on each chart the pullback of the integral limit is isomorphic
to the limit of the extended standard quotient tower. That limit is finite
free by the coefficient limit at powers of \(\ell\) and its finite products.

Local freeness implies flatness, so derived rationalization agrees with
ordinary rationalization in degree zero. Extension of scalars preserves
local finite freeness, giving a constructible module using the whole scheme
as a single stratum. Its placement in degree zero gives bounded
constructibility.

The integral argument implements the lisse reduction equivalence in the
direction from a compatible system to a lisse integral module. The
coefficient limit, reduction equivalence and constructibility conventions
are those of Bhatt and Scholze, Lemma 6.8.2(1), Proposition 6.8.4(1), and
Definitions 6.8.6 and 6.8.8. [The pro-étale topology for schemes](https://arxiv.org/abs/1309.1198v2)
