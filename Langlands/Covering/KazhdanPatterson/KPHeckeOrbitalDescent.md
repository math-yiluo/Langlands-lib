# Conjugation on the quotient for Hecke integrals

Two lifts of an element in a central extension differ by a central coefficient.
The lemma `sectionMap_inv_mul_mul_eq_of_projection` therefore permits the use of
any lift in the conjugation defining `coverOrbitalIntegral`.

The function `coverOrbitFunction` descends this conjugation to the left quotient
by the centralizer of the base element. It uses the condition that all lifts
of this centralizer commute with the lifted element. The integral of the
descended function agrees with `coverOrbitalIntegral` because `Quotient.out`
represents its own coset. At a lift of the base element, pullback through the
projection preserves the ordinary orbital integral.

The condition for descent holds for `kpTwistedStarMap`. The factors from the
sign and the determinant correction are central, and the nth-power factor
commutes with lifts of elements of the base centralizer by
`pow_commute_of_commute_projection`. This justifies the use of the same quotient
on the two sides of the comparison in Kazhdan–Patterson §5, p. 209.
