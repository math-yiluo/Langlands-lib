# The three Fourier types from the exceptional morphism

`WeilFourierTypeExchangeReduction` states that `ExceptionalKernelMorphismStatement`
implies `WeilFourierTypeExchangeStatement` in the same universe. In both propositions,
`k` is a finite field, `ℓ` is a prime distinct from the characteristic of `k`, and `ψ` is a
nontrivial additive character. For an irreducible lisse Weil sheaf `F` on a dense open
`j : U ↪ A¹_k` with a geometric constituent `L_ψ(a x)` for `a` in an algebraic closure
of `k`, the premise supplies a closed point datum `P` and a nonzero Weil morphism from
`j_* F` to `P.kernelSheaf ψ`.

After shifting by `[1]`, the forward Fourier formula identifies the target of this
morphism with the Fourier transform of a punctual complex. Use the inverse of the
Fourier equivalence of perverse sheaves to obtain a simple inverse transform of the
middle extension and a nonzero map from it to that punctual complex. A middle extension
in standard cohomological degree `−1` has no nonzero map to a complex in degree `0`
by `WeilComplex.homologySheaf_map_bijective` at `0`. The simple inverse transform is
therefore of punctual type by `WeilComplex.simple_iff` and
`FourierPointDatum.isPunctualFourierType_toComplex`. Its corresponding closed point
datum has a simple coefficient sheaf, so the forward Fourier formula identifies
the original middle extension with the kernel complex of that datum.

For the full classification, `WeilComplex.simple_iff` gives either the punctual case
or an irreducible middle extension. The exceptional morphism and the preceding argument
give kernel type if the middle extension has a linear Artin–Schreier constituent. The
absence of such a constituent is the defining condition for the third type.

The transform of a nonexceptional middle extension is again an irreducible middle
extension by `exists_middleExtension_fourierTransform`. If the output had a linear
Artin–Schreier constituent, the exceptional morphism and the forward formula would give
a nonzero map from the output to the transform of a punctual complex. Pulling back that
map by Fourier full faithfulness gives a map from the input middle extension to a
punctual complex, which vanishes by the same cohomological argument. The two closed-point
formulas are supplied by `Langlands.Correspondence.Laumon.FourierTypes.ClosedPoint`.

The classification and transform formulas are from Laumon (1987), (1.4.2) and Théorème
(1.4.2.1), pp. 148–149. The simple perverse classification into punctual and
middle-extension cases is BBD (4.3.1)(ii), p. 112.
