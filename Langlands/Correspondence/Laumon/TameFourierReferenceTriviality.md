# Trivializations of the local Fourier reference lines over the tame closure

The reference complexes in Laumon (1987), Proposition (2.5.3.1), printed
pp. 165–167, are the constant complex, the Tate twist in degree zero, and
the Kummer line tensored with a Gauss line from the constants. The
trivializations here use the tame closure of the end field defined in
`TameCovers`.

The tame closure contains the algebraic constants, so its spectrum maps
to the spectrum of an algebraic closure of the finite field. Compatible
roots of unity in those constants trivialize the Tate twists through
`leftDerivedUpperStarTateTwistDerivedIsoUnitOfSepClosed`. The Gauss line
of a nontrivial multiplicative and additive character becomes the unit
over the algebraic closure by `nonempty_gaussLine_geometric_iso`.

The tame closure contains an `n`-th root of the uniformizer for every
`n` prime to the residue characteristic. The Kummer part rests on a
general statement, `derivedKummerLinePullbackIsoOfRoot`: for any
morphism `y` to the punctured line and any `n`-th root `r` of the pulled
back coordinate, the derived pullback of the degree-zero Kummer line
along `y` is the unit. The root gives a lift of `y` to the Kummer cover
(`Scheme.kummerCoverLift`). On the cover the character summand is the
regular module by `condensedKummerLinePullbackIso`. A geometric point of
the punctured line enters only to see that the constant root of unity
stays primitive, as in `KummerGeometricPoint`. Derived pullback of a
complex in degree zero is computed by the underived pullback, which
gives the statement in the derived category.

For the end trait, the Kummer sheaf is the pullback of the Kummer line
along the uniformizer coordinate `endUniformizerToGm`
(`endUniformizerKummerPullbackIso`). Composing pullbacks reduces the
tame-closure statement to the general one. The required root identity
is proved for an arbitrary ring receiving the end field and then
specialized to the tame closure.

The unit comparison for the constant adic sheaf gives the constant
case. The Kummer–Gauss tensor product is handled by the monoidal
structure of derived pullback. Its Kummer factor is trivialized as
above. Its Gauss factor comes from the base, and the map from the tame
closure to the base factors through the algebraic constants.
