# Restricted standard weights of the even orthogonal flag

`EvenBlockGeometryStatement` describes the split centre coordinates used to read the standard parameter of an even orthogonal Levi. It is a combinatorial step for the p-adic determinant calculation of AGIKMS v3, Appendix A.6, Lemma A.6.1 and §1.7. The archimedean application is separate.

Write the standard axes in the orientation `wingAxis` of the flag. On the split centre, an axis vanishes precisely when it lies past all intervals of `Even.chartCuts`. This gives two weight-zero lines for each residual axis. For an axis inside an interval, the standard lines of its oriented weight are exactly the oriented axes of that interval, in slot order. The signed block cocharacter based at the original axis is the sum of these axes up to sign.

The description comes from the type D equations on the split centre. Equal levels force equal coordinates, and opposite levels at distinct indices force opposite coordinates. A single remaining zero level is special. In the nonsplit case Galois fixes a cocharacter only if its final coordinate vanishes. In the split case with a last cut at the penultimate axis, the chart records the last axis as a singleton interval. The statement concerns the lattice, so this interval makes no assertion about an inducing representation on that coordinate.
