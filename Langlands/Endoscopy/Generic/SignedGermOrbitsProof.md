# Separation and homogeneity of the nilpotent orbital terms

The theorem `signedGermOrbits` proves `SignedGermOrbitsStatement`.

For a point $z$ of the Lie space, the commutator map takes $w$ to
$[i(z),i(w)]$. For $v=j\cdot z$, matrix conjugation by $\iota(j)$ sends
this commutator to $[i(v),i(j\cdot w)]$. The elements $j\cdot w$ range over
the Lie space since $j$ has an inverse. Conjugation is injective and
$F$-linear, so it gives an isomorphism between the two commutator ranges.
The private lemma `rank_on_orbit` records the resulting equality of
`signedOrbitDimension` along an orbit.

In `signedGermOrbits`, `signedOrbitModulus` gives continuity of the action
and, at each nilpotent representative of the germ data, the support and
square homogeneity of its quotient orbital distribution. This yields the
two homogeneity conclusions in the dimensions `Γ.dim` and `Γ.lowerDim j`,
and identifies each support with the corresponding orbit closure. The
closure exclusion of `signedOrbitSection` then shows that $z$ lies in none
of these supports, except that of the regular term at $r_0$, provided the
representative's orbit is not the orbit of $z$. For a regular
representative at $a\neq r_0$ this follows from distinctness of the
regular orbits. For a lower representative, `rank_on_orbit` would give
`Γ.lowerDim j = Γ.dim`, contradicting the strict inequality `Γ.smaller j`
in `CharacterGerm`. The dimension and quotient formula at $z$ come from the
regular representative at $r_0$, which is $z$ itself.

Finally `QuotientOrbital.descend` provides, for each regular
representative, a nonzero quotient measure whose pushforward is finite on
compact sets and whose orbital integral equals the distribution. With
distinctness of the orbits, `Tempered.orbitalSeparation` gives linear
independence after composition with the Fourier transform
`pairingFourierSB`.
