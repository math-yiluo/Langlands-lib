# Rational coset evaluation on an adelic covering

Let \(P=MU\) be a parabolic over a number field \(F\), and let
\(\sigma\) and \(\iota_U\) be the rational and unipotent lifts through
the adelic covering. A rational point of \(P\) is a product of a rational
Levi point and a rational radical point. The Levi factor lifts into
\(\sigma(M(F))\), and the lift of the radical factor through
\(\sigma\) equals its lift through \(\iota_U\).
Thus `rationalLift_mem_parabolicCoverSubgroup` puts the lift of every
rational parabolic point in the inducing subgroup.

The inducing function is left invariant under that subgroup. The
Iwasawa height is invariant under left translation by \(P(F)\) by the
product formula and under \(U(\mathbb A_F)\) because rational characters
are trivial on the radical. These invariances pass to the parameter twist
through the projection. Consequently `parameterTwistOnCosets` evaluates
the twist at \(\sigma(\gamma)e\) as a function of the rational coset
\(P(F)\gamma\). `parameterTwist_eq_of_representative` identifies it with
the term of the defining Eisenstein sum at any representative.

Right multiplication by a rational point permutes the cosets.
Reindexing the sum proves `eisensteinSeries_leftRationalInvariant`
for the totalized series. The descent and reindexing apply to the sum
in Bernstein–Lapid, *On the meromorphic continuation of Eisenstein
series*, §2.2, equation (2.1), with the compatible lifts of
Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*,
§I.1.3.
