# Compact root entries and vanishing below the middle degree

For the positive system determined by a regular compact Cartan element, `compactVermaWeight` gives the compact Cartan weight of a basis monomial in the lowest Verma module. It adds the roots of its letters, with multiplicity, to the generating weight $\lambda+\rho$. The weight formula follows by restricting the ordered Verma basis calculation to the Cartan in the compact algebra.

Every lifted compact root vector is a nonzero multiple of one of the full root basis vectors, by one-dimensionality. The ordering uses the opposite regular element, so precisely the positive compact lifts correspond to negative letters in this ordering. Distinct slots give distinct letters. The leading coefficient formula for the ordered basis now identifies all entries increasing total degree. Each such entry increments the exponent of the associated letter by one.

`Zuckerman.lowestVerma_vanish_below` applies the resulting matching to relative cohomology with coefficients in the linear maps from a finite compact test module to the lowest Verma module. A Cartan weight basis of the test module and finiteness of the Verma weight spaces allow the use of `hom_vanish_below`. This gives vanishing in all degrees strictly below the number of positive compact roots, with no dominance condition on the parameter.
