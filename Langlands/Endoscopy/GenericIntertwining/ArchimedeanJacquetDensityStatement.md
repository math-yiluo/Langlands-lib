# Rigidity of a Jacquet density

Fix a generic cell with long representative \(w\), a Hilbert representation
\(\sigma\) of the zero Levi and an exponent \(x\). Let \(K(n)\) be linear
forms on the inducing space, with \(n\mapsto K(n)v\) continuous for each
smooth vector \(v\). Suppose the integrals
\[
 J(F)=\int K(n)\bigl(F(n^{-1}w)\bigr)\chi(n)^{-1}\,dn
\]
converge absolutely for every smooth induced section at \(x\) and satisfy
\(J(\pi(u)F)=\chi(u)J(F)\) on the character subgroup.

`JacquetDensityRigidity` asserts that all \(K(n)\) coincide with \(K(1)\)
on the smooth vectors. For a zero Levi element \(m\) with
\(a=wmw^{-1}\) in the character subgroup, it also asserts
\(K(1)(\sigma(m)v)=\chi(a)K(1)v\) for every smooth \(v\).
Continuity of the forms in the inducing vector is not assumed or concluded.

This is a derived open-cell calculation for recognizing ordinary Whittaker
integrals among integrals with variable densities. The substitutions from
`ArchimedeanJacquetWhittakerProof` for cell translations and for zero
Levi conjugation preserve Haar measure. Using the prescribed sections
of `exists_section_on_opposite` with localized smooth scalar profiles
then detects equality of the two continuous coefficients at the identity.
