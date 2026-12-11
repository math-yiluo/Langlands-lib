# The adelic index of a regular rational similitude

The index `regularRationalAdelicIndex D γ hγ` has a first coordinate
given by the rational stable class of \(\gamma\). Its second coordinate
is the ordinary conjugacy class of the real and finite adelic images
of \(\gamma\) within that stable class. Geometric conjugacy persists
under extension to \(\mathbb C\) and to the algebraic closures of the
finite completions. This gives `hasStableLocalComponents_diagonal`,
which places the diagonal images in the subtype defining the second
coordinate.

`regularRationalAdelicIndex_eq_iff` tests equality with a specified
index \((a,b)\). Equality of the stable classes is geometric conjugacy
to the representative of \(a\). Over that equality, equality of the
second coordinates is ordinary conjugacy in the real and finite
adelic factors. The proof uses the defining relation for each
quotient.

`RegularAdelicLiftMultiplicityStatement` gives the cardinality of
rational conjugacy classes in this fibre from any regular rational
lift. The proof replaces the stable representative and the two
ordinary representatives with the lift and its diagonal images.
Transitivity of conjugacy gives an equivalence of the representing
subtypes, which descends to an equivalence of rational conjugacy
quotients. `regularAdelicHasseMultiplicity` then identifies the
cardinal with the relative Hasse multiplicity of the lift's
centralizer inclusion.

This is the indexing step for the adelic regrouping of rational
conjugacy classes in Kottwitz, *Stable trace formula: elliptic singular
terms*, Math. Ann. 275 (1986), §9.6, equation (9.6.2).
