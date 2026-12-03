# Existence and uniqueness of the specified product Moy–Prasad homomorphism

At \(0<r\le s\le 2r\) under alternative (1) of KP §13.5,
`MoyPrasadProductExistenceStatement` states existence and uniqueness
over \(K=F^{\mathrm{ur}}\) and over \(F\) of the homomorphisms specified
by the product construction. Each is surjective with kernel the
depth-\(s\) subgroup.

The clause over \(K\) uses the following explicit premises.

- `UnramifiedMoyPrasadOrderedFactorsStatement` identifies depth-\(s\)
  membership with the corresponding condition on ordered factors.
- `UnramifiedMoyPrasadRestrictionAssemblyStatement` assembles an
  ambient homomorphism with the prescribed restrictions to the
  torus image and indivisible root blocks.
- `UnramifiedMoyPrasadLieGradingStatement` describes the Lie lattices
  at both depths by the centralizer and root weights.
- `UnramifiedMoyPrasadRootComparisonStatement` gives the unique
  specified comparison for each indivisible root block.

The ordered factors generate the depth-\(r\) group. The root
decomposition and the factor comparisons identify the group
quotient with the Lie quotient by the same factors.

The clause over \(F\) uses `MoyPrasadModelStatement` to supply the
models that define `P.moyPrasadLie`. In addition to the inputs over
\(K\), it takes `MoyPrasadUnramifiedLiftTransportStatement`,
`UnramifiedMoyPrasadProductEquivarianceStatement` and
`UnramifiedMoyPrasadProductGaloisStatement`. Transport at the identity
compares all apartment lifts of a downstairs point. Coefficient
equivariance gives a map on fixed classes. The proof of
Theorem 13.5.1 identifies these classes with the base-field quotients
using the connected unipotent special fibre at depth \(s\) and the
corresponding additive descent for the Lie lattice. For every choice
of special torus and apartment lift, the upstairs Lie lattice is
that of the base-changed depth model, and the same unique base-field
homomorphism satisfies `IsMoyPrasadProductHomInLift`. Thus its
compatibility is the scalar extension square of
`MinimalCongruentMoyPrasadUnramifiedIsomorphismStatement` for every lift.

Source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition 7.7.5 and the proof of Theorem 13.5.1 under alternative
(1) (printed pp. 475–476, PDF pp. 506–507). The retained book is
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
The 1 November 2024 corrections have no entry for Theorem 13.5.1.
