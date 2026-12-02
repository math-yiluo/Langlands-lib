# The supported class of a graph of the unit

`Langlands.Henniart.Laumon.graphSupportedClassSectionClass` proves
`GraphSupportedClassSectionClassStatement`. The statement compares the mate of the
coefficient map of a graph correspondence with the class of the graph section of the
first projection. The comparison isomorphism depends only on the scheme and the
coefficient category. [Graph and coincidence statements](CurveEndomorphismGraphCoincidence.md)

Write \(K=\mathbf{1}_X\) for the constant complex with \(\overline{\mathbf Q}_{\ell}\)
coefficients and \(M=Lp_2^*K\), \(N=Rp_1^!K\) on \(X\times_k X\). The monoidal unit
isomorphism for \(Lp_2^*\) identifies \(M\) with the unit on the product. Using
`unitIhomIso`, the proof takes
\[
  \psi \colon N \xrightarrow{\sim} [M,N]
       \xrightarrow{\sim} K \boxtimes D_X K ,
\]
where the second isomorphism is the inverse of `kunnethVerdierMap`. This constructs
\(\psi\) before introducing the endomorphism. [Unit correspondence classes](UnitCorrespondenceClass.md)

For a graph correspondence with support \(s=(1,h)\), the coefficient map is the inverse
unit isomorphism \(Lh^*K\to K\), followed by \(\iota : K \xrightarrow{\sim} R(1_X)^!K\).
The identities \(p_2\circ s=h\) and \(p_1\circ s=1_X\) give the ordinary and
exceptional transport isomorphisms in `Correspondence.supportedClass_eq`. The ordinary transport
respects the unit by `boundedConstructibleUpperStarComp_hom_app_unit`. The exceptional
transport composed with \(\iota\) is `sectionClass`.

`Correspondence.mate_comp_verdierDualityIso_hom` identifies the mate in the statement
with the transpose of the supported class under \(Rs_! \dashv Rs^!\). The proof applies
`homEquiv_class_comp_of_unit` to `Correspondence.supportedClass_eq` using
`boundedConstructibleExceptionalProjection_unit` for the unitality equation. It obtains
the section \(\iota\) followed by exceptional transport and \(Rs^!\psi\). Replacing the
transported \(\iota\) by `sectionClass` gives the asserted equality.
