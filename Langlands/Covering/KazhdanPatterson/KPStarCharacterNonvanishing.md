# Nonvanishing of genuine characters on star lifts

`HasNonzeroKPStarValue` asks for a nonzero character value at the star of
some element whose $n$th power is regular semisimple.

`hasNonzeroKPStarValue_of_support` uses the good regular support and local
integrability statements for the Kazhdan–Patterson cover, the same hypotheses
as in `kpStarCharacterDeterminationReduction`. For an irreducible admissible
genuine representation with a central character, the distribution character
is nonzero by `CharacterSeparation.exists_distribution_ne_zero`. Since almost
every element projects to a regular semisimple element, the function representing
this distribution must be nonzero at some such lift. Genuineness forces the
lift to be good. The support theorem then expresses its projection as a central
factor times a regular power. The lift consequently differs from the star lift
by a central element, whose action by a scalar preserves nonvanishing.

In rank two with zero determinant twist, `IsKPCharacterLift.rankTwo_trivial_on_roots`
uses this nonvanishing condition to constrain any lift to an irreducible ordinary
principal series. A nonzero value rules out a nonsplit power. In the split case
the pointwise criterion `isKPCharacterLift_rankTwoLinearPrincipal_iff` makes the
weighted value zero unless both ordinary inducing characters are trivial on
$\mu_n$. The weight is positive, which proves the necessity of this condition.
