# Descent of the central pairing through z-extensions

`ReductivePairingStatement` asserts that each dual central cocycle of a connected reductive group gives a unique character of its rational points by z-extension descent from a supplied torus correspondence. One extension suffices to test the relation. It includes all torus presentations, respects pullback and multiplication, and sends every coboundary to the trivial character.

## Characterization

Use the field, separable closure, group action and torus correspondence of [CocenterPairing](CocenterPairing.md). Write $a$ for a cochain in the complex points of the dual centre of $G$ and $\chi:G(F)\to\mathbf C^\times$ for a group homomorphism. If $1\to Z\to J\xrightarrow{p}G\to 1$ is a z-extension, `CentralPairing.AtExtension` requires a simultaneous torus presentation of

$$ ((\pi_1 p)^*a,\ \chi\circ p(F)) $$

on $J$. The relation `CentralPairing.Pairs` requires that $a$ be a cocycle and that `AtExtension` hold for every z-extension. The single-extension criterion retains the cocycle hypothesis. Here $J$ has simply connected derived group, so the torus quotient by its derived group is available to construct the upstairs character. The central kernel is induced, which allows descent on rational points. Comparison uses common refinements of z-extensions.

For $f:G\to H$ pullback means applying $(\pi_1 f)^*$ and precomposing the character with $f(F)$. Multiplication is pointwise on both sides. `CentralPairing.boundary` uses $w\mapsto {}^wt\,t^{-1}$ for a point $t$ of the dual centre. Together, the group law and the value on these coboundaries express dependence only on the cohomology class. The assertion is algebraic, conditional on `TransferFactor.Toral.IsTorusCorrespondence`. It makes no assertion of continuity or of a classification of all characters.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.1 p. 17, the character of the rational points attached to the central class.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §4.3 p. 11 and §§5.3–5.4 p. 14, the pairing on reductive groups and its use for the twisting character. The test by z-extensions is a derived formulation using the torus case and functoriality.
