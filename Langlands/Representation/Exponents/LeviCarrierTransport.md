# Carrier comparisons for represented parabolic functors

This module supplies carrier comparisons for the universe-sensitive steps of the
represented proofs of Renard VI.5.4 by specializing actual Jacquet quotient
transport and cross-universe induction transport.

`jacquet_subsingleton_iff_of_equiv` uses the actual localized-quotient linear
equivalence to transport the condition that the normalized Jacquet carrier
is zero. Normalization changes the action but not this carrier.

`leviInductionUniverseLiftIso` specializes induction transport to the
lift of the coefficient carrier by the field universe. It applies
`leviInductionEquivOfEquiv` to the original and lifted coefficients using
`SmoothRep.universeLiftEquiv`. Both induction outputs have carrier universe
`max u v`, so the resulting representation equivalence gives an isomorphism
in their common output category. [Induction transport](../LanglandsClassification/RegularOppositeLanglandsHead.md)
