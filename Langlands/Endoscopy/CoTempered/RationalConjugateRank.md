# Rational rank is invariant under the outside action

Suppose a rational realization $E$ of the index-two subgroup $H$ matches
the connected family of signed terminal data $C$. Let $\theta$ be the
outside conjugation on $H$. Then `Matches.conjugate_rank` proves
$$
E.\mathrm{rankProperty}(t)(A)\ \Longrightarrow\
E.\mathrm{rankProperty}(t)(\theta^*A).
$$
This connects the series convention of AGIKMS, §B.2, to the signed action
of §§B.4–B.5. The argument does not require conjugation to preserve a
particular association class.

For a subset $I$ of the simple roots of a chart with $r$ simple roots,
`atSet` is the terminal quotient in degree $r-|I|$. An irreducible in
the series at $I$ has nonzero `atSet I` by irreducibility of the sharp
object. Its `atSet J` vanishes for $|J|<|I|$ by
`rationalAubertRankFunctor_vanish`. If two irreducibles have linearly
isomorphic terminal quotients at every such degree, either strict
inequality between their series ranks would identify a nonzero space
with a zero space. This proves `series_card_eq`.

`chartConjugate` transfers $\theta^*$ through $E$. The equivalence
`Matches.conjugateDegree` first returns to the concrete family, uses
the signed `conjugationIso`, then transports back and cancels the two
inverse chart changes. Thus the original and conjugate irreducibles
have equal series ranks. For a general representation, an irreducible
subquotient of the conjugate pulls back to one of the original since
$\theta^{-1}=\theta$. Applying this equality of ranks to each such
subquotient gives the asserted implication.
