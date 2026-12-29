# Cutting a spectral test space by its local height classes

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
pp. 62–64, restricts the test function to a spectral component and then
to a class of heights. The first lines on p. 64 use a finite decomposition
inside the spectral test space. This module proves the decomposition on
ordinary nonarchimedean source tests under a precise multiplier hypothesis.

Fix the ordinary identification `hα` and a prescribed central character
as in `SourceCentre`. The height is taken modulo the heights of that
central subgroup. The map `sourceHeightCut C hα q` retains exactly the
points of class `q`. The pointwise formula follows by transporting the
central cut through the ordinary height comparison. Compactness modulo
the central subgroup gives a compact set of representatives. Local
constancy of the height makes its image there finite, and central
translation preserves the class. Consequently only finitely many cuts
can meet the support. The cuts sum to the test, and `sourceClassSlice_cut`
describes their action on the representative slices.

`sourceSpectralTests C outside` is the common kernel of the given linear
forms. `SeparatesSourceHeights C A` requires that for every two distinct
classes some scalar function of the height class distinguishes them and
multiplication by it preserves the space `A`. For a chosen class \(q\)
and another class \(r\), the normalized multiplier
\[
   \frac{d(X)-d(r)}{d(q)-d(r)}
\]
preserves the values on \(q\), kills those on \(r\), and preserves all
zeros already obtained. Finite induction on the classes meeting the
support proves `sourceHeightCut_mem`. Summing the cuts proves
`sourceSpectralTests_eq_iSup`, the equality with the submodule generated
by the `sourceTraceComponent` spaces. Separation is a hypothesis even
when the quotient has torsion. The module makes no identification of
the given rows with a particular spectral complement.
