# Local constituent multisets of isobaric data

`FiniteLocalConstituentClass v` consists of a rank index \(r\) and a smooth
isomorphism class of \(\mathrm{GL}_{r+1}(F_v)\). This rank index permits
constituents of different ranks in a single multiset.

`CuspidalOperatorRealization.IsoClass.finiteLocalClass` selects an actual
representative and a spectral presentation with irreducible component at
the chosen finite place. The representative exists by the quotient
construction. The irreducible admissible finite slice and its spectral
presentation are given by `cuspidalIrreducibleAdmissibleFiniteSliceExistence`
and `CuspidalOperatorRealization.exists_presentation_of_finiteSlice`.
The theorem `CuspidalOperatorRealization.finiteLocalClass_isoClass` compares
this choice with any irreducible component from any presentation of a
representative. It transports the chosen presentation through the equivalence
of global realizations and applies
`CuspidalSpectralPresentation.localComponent_isoClass_eq`.

`IsobaricData.localConstituentsAt` maps this class operation over the
global constituents. It retains repetitions, including when distinct
global classes have isomorphic components at the finite place.

This construction gives the finite-place constituent data of an isobaric
representation, in the vocabulary of actual cuspidal realizations and
spectral presentations. Arthur–Clozel, *Simple algebras, base change, and the
advanced theory of the trace formula*, Chapter III, Definition 4.1, printed
p. 202, takes the local components from the cuspidal factors of the inducing
datum. The multiset here records precisely those factors' local classes.

Source `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
