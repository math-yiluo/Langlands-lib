# Density of the regular unitary twists of a standard Levi

`regularUnitaryTwistDense` proves `RegularUnitaryTwistDenseStatement` from
`RationalWeakExpansionRegularIdentity`. The field and the representation
carrier have independent universes.

The proof constructs the standard root presentation from the split component
given by `standardLeviSplitComponentStatement` and identifies the standard
parabolic as a dynamic parabolic by `standardCocharacter`. The normalizer
quotient has a finite set of representatives by
`IsRationalLeviSubgroup.exists_finite_normalizer_representatives_of_dynamicParabolic`.
For each representative outside the Levi, the norm-fixing criterion
`IsRationalLeviSubgroup.mem_pointImage_of_normalizes_of_norm_of_dynamicParabolic`
gives a central point and a rational character whose norm changes under
conjugation by that representative.

For the central point \(x\) and its conjugate \(y\) in the intrinsic Levi,
the proof subtracts the constant \(c(x)c(y)^{-1}\) from evaluation at
\(yx^{-1}\), with \(c\) evaluated after transport to the literal Levi.
The norm change ensures the resulting regular function is nonzero by
`unramifiedEvaluationRegular_sub_algebraMap_ne_zero`. The finite intersection
of the nonvanishing loci is dense on the unitary parameter group by
`isDenseOpenUnitaryRegion_nonzero` and `isDenseOpenUnitaryRegion_biInter`.
The proof transports it to the literal Levi with
`standardLeviUnitaryCharacterHomeomorph`.

For a twist in this locus, `exists_leviIso_of_mem_normalizer` identifies each
point normalizer with an automorphism of the Levi. A normalizer element outside
the Levi factors as a chosen representative times a Levi point. Inverse
conjugation sends the translated central point to the original one. Equality of
the twisted central character with its conjugate would make the corresponding
regular function vanish. The proof applies `isNormalizerRegular_of_centralCharacter`
to conclude regularity and uses density of the locus to conclude density of
`regularUnitaryTwists`.

This is the density form of the central-character separation argument
used in `ParabolicRegularUnitaryTwist`. The source of the separation
argument is Renard, *Représentations des groupes réductifs p-adiques*,
VI.8.5, proof, printed p. 194 in the French version dated 9 July 2026
(`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`).
Waldspurger uses regular orbit points in *La formule de Plancherel pour les
groupes p-adiques, d'après Harish-Chandra*, printed pp. 276 and 289
(`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`).
