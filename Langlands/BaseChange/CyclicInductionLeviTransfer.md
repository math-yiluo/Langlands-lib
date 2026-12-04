# The transfer factor under two-block descent

`CyclicInductionLeviTransferStatement` compares the full transfer factor
`inductionTransferFactor` on a two-block Levi subgroup with the product
of the transfer factors on the two inducing blocks. The comparison
includes the inverse square roots of the two relative discriminants.

The setting is a finite extension `E/F` of `p`-adic fields with equal
ramification indices, a basis `b` of `E` over `F` of length `d`, an
`F`-automorphism `σ` of `E` of order `d = [E : F]` with fixed field `F`
(`IsCyclicAlgebra σ d`), and a
character `κ` of `Fˣ` whose kernel is the norm subgroup. The block
shapes satisfy `m_G(i) + 1 = (m_H(i) + 1) d`, and the ranks satisfy
`r_G + 1 = (r_H + 1) d`. The ambient factor uses an element `e` of
absolute value one with `σ e = (-1)^((r_H + 1)(d - 1)) e`, and the
block factors use elements `e_i` of absolute value one with `σ e_i = (-1)^((m_H(i) + 1)(d - 1)) e_i`. The Levi element,
its restriction, the ambient Levi image of the restricted blocks, the
blocks and their restrictions are all assumed regular semisimple. The
base and extension fields have independent universes.

`inductionTransferFactorOne_twoBlock` proves the positive part. The
Levi Weyl discriminant formula writes each discriminant as the product
of the block discriminants and the relative discriminant.
`restrictionEmbedding_leviEmbedding` identifies the ambient blocks with
the restrictions of the inducing blocks up to rank reindexing, which
does not change Weyl discriminants. The norm in the denominator of the
positive factor becomes the normalized absolute value of `E`. Taking
square roots and cancelling the nonzero factors gives the positive
identity.

`inductionTransferFactorTwo_twoBlock` proves the sign part. By
`cyclicInductionSign`, the second factor is one in odd degree. In degree
`2k` it is `-1` raised to the order of the resultant of a characteristic
polynomial with its conjugate under `σ^k`, which has order two. The
characteristic polynomial of the Levi element is the product of the
block characteristic polynomials, and multiplicativity of the resultant
expands this into the four ordered pairs of blocks. Applying `σ^k`
exchanges the two mixed resultants after swapping their arguments.
Galois invariance of order and the order-zero sign from swapping give
the mixed terms equal orders, so together they contribute an even
order. The two diagonal resultants give the block signs. The mixed
resultants are nonzero because the conjugate characteristic
polynomials are coprime at a regular restriction.

These are the positive and sign comparisons in Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires*
(1991), Théorème VIII.5, formulas (1)–(4), printed pp. 894–895. The
norm and ordered resultant forms of the factors are those of
Henniart–Herb, *Automorphic induction for GL(n)* (1995), §§3.2–3.3,
printed pp. 139–140.
