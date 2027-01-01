# Chamber traces above the base of a Levi face

Fix a face from `DescentFace` and a Schwartz–Bruhat test $f$ on the
ambient group. There is an upper bound for the ambient open level $K$
and, given $K$, an upper bound for the level in the face Levi. Assume
these bounds, a full height lattice and admissibility of the characters
on both groups. Keep the parabolic charts and the realization of the
ambient chamber system and choose its base to be the face union the
inner base chamber.

Take any tempered inducing datum on the smallest Levi. Let $A$ compress
$f$ in the resulting ambient system and $T$ compress the normalized
constant term of $f$ in the inner system, at the same unitary parameter
in both regular sets. For every sufficiently small auxiliary parameter
$\ell$, simultaneously for every inner chamber $U$,
$$
A.\mathrm{raw}(S\cup U,\ell)=T.\mathrm{raw}(U,\ell),
$$
where $S$ is the face. The relative weight of the ambient trace at $S$
equals the compressed inner weighted trace $T.\mathrm{value}$.

This is an internal reduction of the face calculation in rational
descent. The normalized evaluation in `FaceEvaluation` transports traces
of compatible operators to the constant term. The independent Haar
scales in the two directions of standard intertwining cancel in the
normalized chamber formula. Passing from the chamber traces to the
relative weight uses uniqueness of the weight in the face arrangement.
