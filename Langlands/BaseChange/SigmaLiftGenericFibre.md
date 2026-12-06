# The generic fibre of local cyclic base change

`Langlands.BaseChange.sigmaLiftGenericFibre` proves `SigmaLiftGenericFibreStatement`
at its five independent universe levels. Let `E/F` be a cyclic extension of a
characteristic-zero nonarchimedean local field. For positive-rank `GL_n(F)`,
let `π` be irreducible, admissible and essentially square-integrable, and let
`π'` be admissible and Whittaker-generic. If the two have a common irreducible
admissible σ-lift on `GL_n(E)`, then `π'` is equivalent to the determinant
twist of `π` by a character trivial on `N = N_{E/F}(Eˣ)`. The two σ-lift
identities allow separate intertwiners and nonzero constants.

The Lean proof applies `sigmaLiftGenericFibreReduction` to two instances of
`ellipticDiscreteTraceSeparation`. In the reduction, Schur's lemma makes the
upstairs intertwiners proportional. Regular transfer and the elliptic norm
criterion then give proportional downstairs traces on regular elliptic tests
supported where the determinant lies in `N`. Averaging over the character group
of `Fˣ/N` and using finite elliptic trace separation give twist rigidity on
these tests. Applied to `π` and itself, rigidity shows that its trace is
nonzero on some such test. The proportionality gives the same nonvanishing
for `π'`, which forces essential square-integrability by elliptic character
vanishing outside the essentially square-integrable class of generic
representations. The rigidity application to `π` and `π'` then gives the
required twist.

The two applications account for the two separation instances.
The comparison with `π'` uses family-carrier level `max uV uV'` and
reference-carrier level `uV'`. The self-comparison uses `uV` for both. The
field and finite index levels are `u` in each instance.

Henniart–Lemaire, *Changement de base et induction automorphe pour GL(n) en
caractéristique non nulle*, Mém. SMF 124 (2011), II.4.8, Lemme (2), printed
pp. 90–91, obtain proportional character values via their Shintani identity
and apply the restricted elliptic pairing. The Lean reduction obtains
proportionality directly on the tests using their regular transfer
(I.2.5, Proposition (2)). The finite separation proof uses the pairwise
elliptic orthogonality of Clozel, *Invariant harmonic analysis on the
Schwartz space of a reductive p-adic group* (1991), Theorem 3, printed
pp. 110–111, after filtering by the central character and applying a common
real determinant twist.
