# The generic specialization cone of a perverse complex

The theorem `curvePerverseOriginGenericCone` proves
`CurvePerverseOriginGenericConeStatement`. For a complex with perverse Weil
realization, the generic specialization cone on the arithmetic origin trait is
isomorphic to a lisse sheaf shifted by \([1]\).

The proof applies `curvePerverseOriginGenericConeReduction` to
`curvePerverseOriginSpecializationMono`. The latter gives injectivity on
\(\mathcal H^{-1}\) of the specialization map over the generic point. The
reduction uses this injectivity and the perverse cohomology bounds to place the
cone in degree \(-1\), where its constructible cohomology sheaf is lisse on the
generic field.

The generic cone is the one used by Laumon (1987), (2.2.1) and the proof of
Lemme (2.2.1.1), p. 155. The arithmetic specialization triangle is the
construction in Fu (2014), Lemma 4.1.
