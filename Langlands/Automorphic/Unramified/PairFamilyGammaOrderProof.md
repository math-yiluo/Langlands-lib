# Finite-place gamma orders for two cuspidal pair families

The theorem `Langlands.Global.CuspidalPairFunctionalEquation.pairRankFamilyGammaOrder`
compares the finite-place gamma orders for families whose ranks may vary
with their indices. It takes the matching premise
`CofiniteSphericalPairRankFamilyMatching` and the functional equation inputs
of each constituent. It also assumes that each initial lower-family
character `η j` has trivial archimedean component
(`HasPrescribedInfinityComponent 1`). `pairFamilyGammaOrder` specializes
this theorem to constant rank functions to prove
`PairFamilyGammaOrderStatement` with all six universe parameters.

`exists_pairFamilyTwistedMatching` gives a finite set outside which the
ordinary and dual Euler factors match under every auxiliary twist. The proof
inserts the place \(v\) whose gamma order is sought and uses
`ramifiedTwistIsolation` to choose two characters trivial at infinity. The
first is sufficiently ramified throughout the enlarged set. The second is
trivial at \(v\) and sufficiently ramified at every other place of the set.
The depth bound from `exists_pairFamilyTwistDepth` makes each lower gamma
order zero at the places of high ramification and does the same for each
upper gamma order after norm pullback.

For each auxiliary character `χ`, the lower twists `η j * χ` are trivial
at infinity because both characters in the product are trivial there.
Pullback by the idèle class norm preserves triviality at infinity, so the
upper twist meets the same condition. With these conditions,
`exists_pairFamilyComparisonInputs` applies the supplied pair functional
equations to the twists. It takes the
product of the lower equations and the product of the upper equations
grouped over the base field and supplies meromorphic constituent gamma
factors at the exceptional places of that comparison. At each auxiliary
finite place, `pairFamilyFiniteGammaOrderMatch` gives equality of the two
product orders, using the common Euler factors outside the enlarged set
and the vanishing orders inside it. The archimedean products on each side
are independent of the auxiliary character by `AutomorphicTwistSetup.localFactors_inl`.
`twoTwistGammaOrderMatching` first identifies the orders of the
archimedean products and then cancels those orders to isolate \(v\).

At \(v\), multiplication by the second character leaves the lower local
characters equal to their original twists. At every \(w\) above \(v\) the norm
pullback of the second character is trivial. The proof uses
`AutomorphicTwistSetup.localFactors_inr_of_finiteComponent_eq` and additivity
of `meromorphicOrderAt` on finite products to express the product orders as
the sum over the lower family and the nested sum over the upper places and
family.

This is the finite-family order comparison derived from Henniart and Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*, §8.16,
printed pp. 180–183, especially the two choices of twist in (16)–(19).
The retained source `henniart-herb-1995-induction` has SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
