# Weyl interchange for a flat section average

`KPSectionAverageNormalizedIntertwiningStatement` takes the factorizable
section comparison, a star character for the source inducing data, and its
transport to the Weyl-conjugate subgroup. Both averages use invariant
probability measures on their respective star quotients. In the dominant
chamber, applying the standard intertwining integral to the flat deformation
of the source average gives the target average of the height-normalized
integral times the output Iwasawa height. The output height uses the
Weyl-permuted flat parameter.

The proof applies the intertwining identity in
`KPFactorizableSectionsProperties` to the twisted section and star
characters. Conjugation of a diagonal by the inverse Weyl lift permutes its
coordinates. Reindexing the product in the height character gives the matching
twist on the output. `kpSectionAverage_flatBorelFamily` expresses the two
twisted averages in terms of the original characters, and the Iwasawa height
is restored on the target by the definition of the height-normalized integral.

This specializes the interchange of the star average and the standard
intertwiner in D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), 35–142, §II.1, pp. 109–110. The explicit height
accounts for taking the output of the integral in the flat picture.
