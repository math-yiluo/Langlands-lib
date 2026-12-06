# Descent through a surjection on compact pictures

Let \(D(t)\colon I_0(t)\twoheadrightarrow I_1(t)\) be a family of surjective
intertwiners with one map \(d\) between its compact charts. Let \(P\) be a
rational family from \(I_0(t)\) to \(I_2(t)\). If the numerator of \(P\) vanishes
on \(\ker D(t)\) for \(t\) in a nonempty open set, then
`RationalFamily.exists_factorThrough` produces a rational family \(Q\) from
\(I_1(t)\) to \(I_2(t)\) with the same denominator and
\(Q_{\mathrm{num}}(t)D(t)=P_{\mathrm{num}}(t)\).

The compact restrictions of the induced vectors form the same subspace at
every parameter. Thus a vector in \(\ker D(t)\) can be carried to the kernel
at any other parameter by keeping its compact restriction fixed. The
identity theorem extends the vanishing of the chart numerator on that vector
from the open set to every parameter. The resulting numerator descends by
linear quotient and is equivariant because \(D(t)\) is a surjective
intertwiner.

At one parameter the proof chooses a linear section of the surjection and a
linear retraction of the compact restriction. Together these give a fixed
lift on the compact charts. At each parameter the vectors in its image, when
applied to restrictions of actual induced vectors, are restrictions of
preimages under \(D(t)\). Precomposing the chart numerator with this fixed
lift gives the polynomial chart numerator for the descended family. Keeping
the denominator gives regularity at every point where \(P\) was regular.

For a cleared composition \(P=R\circ L\), suppose that the values of \(L\)
factor as \(E(t)D(t)\), with \(D(t)\) surjective and both maps constant
on the compact charts. Where \(L\) and \(R\) are regular, the cleared
composition forces the numerator of \(P\) to kill \(\ker D(t)\).
The theorem `RationalFamily.exists_factorThrough_composition` descends \(P\)
to a presentation \(Q\) of \(R\circ E\). Surjectivity gives the cleared
identity for \(Q\) where \(L\) is regular. The constructor
`RationalFamily.ofConstantChart` presents \(E\) with denominator one, so
the identity extends to every parameter by analytic continuation.

Conversely, `RationalFamily.value_comp_of_cleared_factor` starts with any
presentation \(Q\) satisfying the cleared identity for \(R\circ E\).
It obtains the cleared identity for \(P=Q\circ D\) on the common regular
locus of \(L\) and \(R\) by cancellation. The same continuation argument
with the presentation of \(D\) extends this identity. At a point where
\(Q\) and \(P\) are regular, their values then satisfy \(Q(t)D(t)=P(t)\).

In the diagram of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
§I.11, pp. 641–643, the factorization through the image of the segment
reversal is the passage from \(N(\sigma w,\rho,\lambda(t))\) to \(N_\sigma(t)\).
