# The ordinary character dictionary on a projected test

Arthur, *The endoscopic classification of representations*, §§3.1–3.2,
uses the discrete coefficients at a fixed radius on a connected component.
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1–3, use parts labelled by infinitesimal and spherical
characters. This module states the regrouping needed to compare their
invariant distributions in the untwisted case.

`HeckeComponent.Dictionary` specifies the inputs from the ordinary
trace formula and the identification of the selected discrete terms.
The automorphism and twisting character are trivial and the compacts
at infinity agree. There is a norm-one lift with the prescribed central
projection and trace estimates. Each class of nonzero discrete coefficient
at radius $t$ with the specified central character maps injectively to
a constituent of the adelic spectrum of that size. The coefficient and
the character evaluated on the respective tests agree separately.
Any remaining term of that size has zero coefficient or vanishing
character on the adelic test.

Assuming the component, regrouping, unit sum and level sum statements,
`HeckeDictionaryStatement` gives the sum over the shell of infinitesimal
characters on the adelic test, with value the component invariant trace
on the projected test. If the adelic coefficients are semi-finite and
the dictionary holds for the same pair of tests at every nonnegative
radius, the component traces sum to the adelic trace. The existence of
the dictionary, including its character comparison after projection,
is an input.
