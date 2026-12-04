# Conductor bounds and fixed vectors for the summands of `L²([G'])` at one place

Module `Langlands.Automorphic.DivisionMemberGammaLevelProof`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

`divisionMemberGammaLevel : DivisionMemberGammaLevelStatement` proves the proposition of
[`DivisionMemberGammaLevelStatement`](DivisionMemberGammaLevelStatement.md). Let `G' = Aˣ` for a
central division algebra `A` of dimension `(r + 1)²` over a number field `E`, and let `w` be a
finite place at which `E_w ⊗[E] A` is a division algebra or is isomorphic to `M_{r+1}(E_w)`. Fix a
nontrivial unitary additive character `ψ` of `E_w`. Then the orders at `X = q_w^(-s) = 0` of the
gamma factors at `w` (`IsMemberGammaFactor`) of the irreducible summands of `L²([G'])` are bounded
below. For every integer `N` there is one open subgroup of `G'(E_w)` that fixes a nonzero vector
in every summand whose gamma factor at `w` has order at most `N`.

## Proof

The proof is one line:
`divisionMemberGammaLevelReduction divisionMemberGammaSplitLevel`.

* `divisionMemberGammaLevelReduction` (module `Langlands.Automorphic.DivisionMemberGammaLevelReduction`)
  proves `DivisionMemberGammaSplitLevelStatement → DivisionMemberGammaLevelStatement`. The
  hypothesis on `w` is a disjunction. At a place where every nonzero element of `E_w ⊗[E] A` is a
  unit, it applies `divisionMemberGammaLevel_of_division` (module
  `Langlands.Automorphic.DivisionMemberGammaDivisionLevel`). That theorem uses the estimates of
  `Langlands.Automorphic.DivisionMemberGammaOrder`, which test the functional equation on a
  difference of indicators of translated lattices whose integral is zero; both zeta integrals are
  then Laurent polynomials in `X`. The lower bound is `one_sub_le_orderAtZero`. For the fixed
  vectors, `U` is the preimage of a congruence subgroup `unitLattice E_w B ℓ` with `ℓ` determined
  by `N`: a summand with no nonzero `U`-fixed vector would have a gamma factor of order larger
  than `N`, by `le_orderAtZero_of_no_fixed`.
  [Reduction proof](DivisionMemberGammaLevelReduction.md)
* `divisionMemberGammaSplitLevel` (module `Langlands.Automorphic.DivisionMemberGammaSplitLevel`)
  proves `DivisionMemberGammaSplitLevelStatement`, the case `E_w ⊗[E] A ≃ M_{r+1}(E_w)`. It applies
  the local conductor bounds of `splitSimpleAlgebraGammaLevel` to the components of the automorphic
  summands at `w`.
  [Split-place proof](DivisionMemberGammaSplitLevel.md)

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, B.1.d
  and B.1.e, printed pp. 79–80: the conductor criterion for `D^×` and the change of additive
  character.
* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics 260,
  1972, Theorem 3.3: the functional equation that defines the gamma factors.
* H. Jacquet, I. I. Piatetski-Shapiro, J. Shalika, *Conducteur des représentations du groupe
  linéaire*, Math. Ann. 256 (1981), §5.1: the conductor at a split place.

The pages of the two proofs give the exact locators. The case distinction is internal to the
Library.
