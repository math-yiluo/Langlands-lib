# Kernel translations of the relative geometric cycle

`AuxiliaryTranslationStatement` concerns two geometric lifts and two pullback tori for the same z-extension in characteristic zero, with the lifted differential. There exists a map of complexes from the point complex of the kernel torus realizing central insertion. For any such map and a prescribed representative $X$, translating the two rational auxiliary elements by $c,b$ in the kernel multiplies $X$ by the image $Y$ of the point cycle for $c/b$. Both $Y$ and $XY$ are cycles, and $XY$ is the unique representative for the translated data with fixed geometric lifts.

The map is from `SourceTorus.torusPointsComplex` to the relative geometric complex. Its degree-one coordinate satisfies `AuxiliaryTorus.Inserts`. The operation `zTranslate` is left multiplication by the rational image under the inclusion in the z-extension. The quotient $c/b$ uses the inverse on the second torus point in `AuxiliaryTorus.Represents`. In particular simultaneous translation by the same kernel element leaves the representative unchanged.

This is the kernel case of central translation on the geometric side, applied to both entries of a relative invariant. It computes the change before pairing with a dual cycle.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 42–43 for the two ordered coordinates and §5.1 p. 54 for multiplication of the geometric invariant by the image of a central point.
