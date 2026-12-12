# Faithfulness of the family of Verma modules

For a split Cartan subalgebra and a fixed real-regular chamber,
`eq_zero_of_forall_highestWeightVermaAction_eq_zero` proves that an
enveloping algebra element acting by zero on the Verma modules of all
highest weights is zero. The ideal `vermaFamilyAnnihilator` is the
intersection of the kernels of these actions.
`vermaFamilyAnnihilator_eq_bot` expresses faithfulness as the vanishing
of this ideal.

The proof uses the PBW basis ordered by chamber weights. In the mirror
Verma quotient, the coefficient of the class of \(1\) is the
evaluation, at the Verma parameter, of the Cartan-only PBW terms.
Varying the parameter shows that these terms vanish for an element in
every Verma right ideal. The common annihilator is closed under
commutators. At each filtration degree its PBW symbols therefore form
a set preserved by the infinitesimal coadjoint derivations and
vanishing upon restriction to the Cartan coordinates. Opposite root
vectors give the transverse derivatives by
`exists_transverse_weight_bracket`. Applying
`eq_zero_of_derivation_stable_restriction` to the highest PBW degree
forces the element to vanish. The enveloping antipode converts the
right ideal argument to the left highest-weight actions.

This is a filtered-algebra consequence of the PBW theorem and the
split Cartan root-space brackets. It uses the same transverse
derivatives as the injectivity proof of the Harish-Chandra projection.
