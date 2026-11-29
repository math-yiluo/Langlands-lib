# Partial derivatives of exterior tensors over local fields

The theorem `Langlands.AllFieldBZ.Derivative.partialDerivativeExteriorTensor`
proves `Langlands.AllFieldBZ.Derivative.PartialDerivativeExteriorTensorStatement`.
It gives the natural comparison of Zelevinsky (1980), Proposition 3.7(a),
for the Library's smooth complex representations over a nonarchimedean local
field. The field and representation carrier universes are independent, and
both ranks may be zero.

The partial derivative is definitionally the smooth character-coinvariant
functor for the subgroup of elements \((1,u)\) with \(u\) upper unipotent in
the second block. On the exterior tensor the action of \((g,h)\) is
\(v\otimes w \mapsto gv\otimes hw\). The first isomorphism,
`Langlands.Derivative.PartialTensor.localizationTensorIso`, sends
\([v\otimes w]\) to \(v\otimes[w]\). The tensor and character-quotient
universal properties give inverse maps, and the left-block action on the
first factor makes this an equivariant comparison natural in both inputs.

The second isomorphism uses `TopLocalization.topLocalizationIso` in
`Langlands.AllFieldBZ.Derivative`. It identifies the right factor's full
upper-unipotent character coinvariants, bundled as a \(\mathrm{GL}_0(F)\)
representation, with the actual normalized top derivative. The proof takes
its product with the identity isomorphism of the left-factor identity functor
and applies `firstFactorFunctor`. Composing the two natural isomorphisms
retains the original left representation and gives the induced action of
\(\mathrm{GL}_a(F)\) on the resulting tensor through that factor.

Source `zelevinsky-1980-induced-ii`, Proposition 3.7(a), printed p. 182
(PDF p. 19), SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
