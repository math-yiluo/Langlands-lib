# Spherical irreducible genuine principal series from linear tuples

`IsKPTameTupleSeries` relates a tuple $z$ of nonzero complex numbers in the
linear field model to an inducing datum $P$ on the covered torus in a second
field model. It requires the canonical tame condition and prescribes the
central restriction on the power section as the diagonal product of the
transported unramified characters of values $z_i$.

For a homeomorphic field isomorphism, `kpTransportCharacter_apply_ord` proves
that the transported character attached to $a$ takes the value $a^m$ on a
unit of the field of additive order $m$. This follows from preservation of
order and the agreement of the two order conventions on nonzero elements.
In particular the transported characters are trivial on integral units.

`exists_kpTameTupleSeries` assumes a normalized integral splitting of the
parameter-$c$ Steinberg cover for the Hilbert symbol or its inverse at a
tame place, with the corresponding values on Steinberg defects. Write $d$
for the matrix size. Under $\gcd(n,d(1+2c)-1)=1$ and irreducibility of the
linear principal series of $z$, it constructs a datum satisfying
`IsKPTameTupleSeries` with irreducible admissible genuine principal series
and a one-dimensional space of vectors fixed by the integral lift.

The construction applies `exists_kpTameTupleCharacter` to the transported
characters. For `IsKPTameTupleSeries.isIrreducible` the power formula gives
the ratio of the two transported characters on each positive root.
`kpTransportCharacter_ratios` excludes both the absolute value and its
inverse. Thus the criterion `kpPrincipalSeriesIrreducibility` applies. The
admissibility and fixed-line assertions follow from
`KPPrincipalSeriesCharacter.isAdmissible_principalSeries` and
`KPPrincipalSeriesCharacter.rank_fixedVectors_principalSeries_eq_one`.
The tuple prescription here concerns the torus. Identifying the traces of
spherical tests and proving a distributional character lift are separate
questions.
