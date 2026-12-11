# The away Hecke double coset of virtual Frobenius

`FixedTuple.TraitFrobeniusAwayHeckeStatement` expresses the away Hecke
condition at the residue point for a fixed tuple of the Harris
correspondence with transporter \(\operatorname{op}(g^{-1})\).
`FixedTuple.exists_traitFrobeniusAway_mem_doubleCoset` proves the
condition for frames representing the source level.
In any frame representing the source level, virtual Frobenius acts by
right multiplication by an actual point of \(H g H\), where \(H\) is
the compact open subgroup obtained by inverse-unop from the target
level. This is the away level relation in Kottwitz, *Points on some
Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992),
§16, pp. 429–430.

The proof applies the fixed tuple's translated orbit identity to the
chosen frame. The first leg forgets level and the second leg
precomposes the frame with right multiplication by \(g^{-1}\).
Equality of the target level orbits gives a level element \(u\)
relating these maps. Evaluating the resulting map equality at \(xg\)
identifies the multiplier as \(g\,\operatorname{unop}(u)\).
Since the level subgroup is closed under inversion,
\(\operatorname{unop}(u)\) lies in \(H\).
