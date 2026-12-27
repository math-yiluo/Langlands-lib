# The sign for ordinary Lie algebra factor choices

`Langlands.Endoscopy.Tempered.OrdinaryPinningSignStatement` applies the first-factor comparison in AGIKMS, Appendix D, proof of Lemma D.3.1 (pp. 186–187), to the Lie algebra conventions of `LieTrace.OrdinaryContext.FactorChoice`.

Work over a nonarchimedean local field with a separable closure of characteristic zero. Take an ordinary context `C` with connected reductive quasi-split group `S`. Rescale the simple root vectors on its simply connected cover by Weyl-invariant, Galois-equivariant root scalars `b`, assuming the resulting pinning gives a rational splitting. Replace only the splitting of the cover in `C` to form `C'`. Take a diagram `D` and a factor choice `c` for `C'`. On the torus of the quasi-split image, assume a compatible Galois root datum and χ-data. The roots in `RH` are exactly those among the ambient roots `R` whose coroot is killed by `c.sT`.

There is a function `B` recovering `b` on the simply connected torus of `D` under every conjugating isomorphism. There is an integral sign ε whose complex value is

\[
\prod_{O\text{ symmetric in }\Gamma\backslash(R\setminus R_H)}
 \chi_{\alpha_O}\big(B(\alpha_O|_{T_{\rm sc}})\big),
\]

with `O.out` as representative and pullback along the cover. The same diagram in `C` admits a factor choice `c₀` with unchanged a-data and dual torus character, and \(I_0=I\varepsilon\) for the two first factors. For every nonzero complex \(w\) this gives \((I_0 w)^{-1}=\varepsilon (I w)^{-1}\). The result compares the two choices and leaves the determination of the other factors open.
