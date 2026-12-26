# Proof of the rational label equivalence

`unipotentLabelEquivalence` constructs representatives before passing
to the equivalence. For $x$ unipotent in a global component, every
localization is unipotent by `ComponentLocalization.unipotent_iff`.
The compact containment assertion of `unipotentBounded` therefore
applies outside $S$, since the test data put every infinite place in
$S$. Now `RationalOrbit.ofUnipotent` gives an orbit with rational point
$x$ and semisimple part one. Its orbital label belongs to the unipotent
part of the basis.

Given an elliptic unipotent index, use ellipticity to write it as the
label of an orbital class. `DistributionBasis.exists_rational_unipotent`
with `jordanLocalization` finds the image of a rational unipotent point
in that class. The orbit just constructed has the same class, since an
orbit is determined by any point of it.

Choose one such representative per index. Map the index to the
component and the local conjugacy class of the unipotent factor.
This lies in `rationalUnipotentLabels` by the rational Jordan
decomposition. With the given hyperspecial levels, `unipotentClass`
identifies equality of orbital labels with equality of these tagged
classes. This proves injectivity and the claimed formula for every
representative, including those with a nontrivial semisimple part.
For surjectivity, start with a rational element realizing the given
local class. The first construction supplies a representative with
semisimple part one. Its label is elliptic by `unipotentClass`, and
its unipotent factor is the initial element.
