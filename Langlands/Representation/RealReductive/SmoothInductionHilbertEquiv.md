# The smooth globalization comparison for normalized induction

For unitary inducing Hilbert data $σ$ and any complex exponent $ν$, `ParabolicPair.smoothInductionHilbertEquiv P σ ν hσ` is a continuous complex linear equivalence

$$
P.\mathrm{normalizedInductionSmooth}(σ,ν)\ \simeq\ \big(P.\mathrm{normalizedInduction}(σ,ν)\big)^\infty.
$$

The source carries `smoothInductionTopology`, with all ambient right derivative words measured uniformly on the maximal compact subgroup. The target is `HilbertSmooth`, with all Lie derivative words measured in the Hilbert norm. `smoothInductionHilbertEquiv_apply_action` identifies left translation on sections with the restriction of the Hilbert action. This comparison for the smooth induction of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.3, printed pp. 17–18 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`), holds on the entire spaces. It requires no connectedness condition.

The forward map takes the Haar class of the compact restriction. It is injective because continuous functions on the compact group are determined by their Haar classes and compact restriction determines a section. The continuous embedding into the Hilbert space takes difference quotients for left translation to those of the Hilbert action. Thus each Lie derivative of the image is the image of `smoothInductionDerivative`, so the range consists of smooth vectors. Left differentiation on sections is continuous by `continuous_coverInducedSectionLeftDerivative`. Inducting from the last letter of a word gives continuity of all Hilbert derivative coordinates, hence of the map to smooth vectors.

The continuous inverse is `smoothInductionReconstruct`. It recovers the original Hilbert class, which suffices for both inverse identities by the injectivity just proved. The formula in `smoothInductionHilbertEquiv_symm_apply` evaluates the inverse section at $g$ by continuous evaluation of the vector translated by $g^{-1}$.
