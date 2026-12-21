# Varying intertwiners in fixed smooth pictures

Let \(A:I_P(\sigma,\nu)\to I_Q(\tau,\mu)\) be a linear
\(G\)-intertwiner of smooth inductions for two parabolic pairs of the
same real reductive group. To work in the fixed fibers at \(x,y\), set
\[
 A^{x,y}=T_{\mu,y} A T_{x,\nu},
\]
where \(T\) is the change of exponent from `ArchimedeanFlat` for
the corresponding inducing representation. This defines `inPicture`.
It commutes with scalar multiplication and composition through any
choice of intermediate exponent. It is \(K\)-equivariant, so it sends
\(K\)-finite vectors to \(K\)-finite vectors.

## Finite expansion

Suppose that \(\tau\) is admissible for the maximal compact subgroup of
the zero Levi of \(Q\). For one \(K\)-finite \(F\) in the source at \(x\)
and any family \(A_t\) as above with both exponents varying, put
\(v_t=A_t^{x,y}F\). The theorem `inPicture_expansion` gives fixed
\(K\)-finite smooth sections \(B_1,\dots,B_n\) in the target at \(y\)
and continuous linear forms \(L_j\) on the corresponding Hilbert
induction with
\[
 v_t=\sum_{j=1}^n L_j(\iota v_t) B_j.
\]
Here \(\iota\) is the inclusion `normalizedInductionEmbed`. The
parameter set is arbitrary and the intertwiners have no continuity
assumption.

The proof first checks injectivity of the Hilbert inclusion using
continuous restriction to \(K\) and `ext_compact`. The source orbit
span \(W\) of \(F\) is finite-dimensional. Its matrix action in a
basis is continuous since the orbit maps in Hilbert induction are
continuous and coordinates on the embedded finite-dimensional space
are continuous. Using the coordinate inclusion `subInclusion` of
`AdmissibleStableFinite`, each \(\iota A_t^{x,y}|_W\) therefore belongs
to one finite-dimensional intertwiner space by the admissibility
transfer of `InductionFrobenius`. Evaluation at the coordinates of
\(F\) puts all the \(\iota v_t\) in a finite-dimensional image. Thus
the \(v_t\) span a finite-dimensional space of \(K\)-finite smooth
sections. Choose its basis and extend the coordinate functionals on
its Hilbert image by Hahn–Banach.

## Pairing with another varying family

The formula reduces \(\Lambda_t(v_t)\), for a family of linear forms
on the smooth target, to the finite sum of products of
\(L_j(\iota v_t)\) and \(\Lambda_t(B_j)\). Thus `inPicture_pairing`
transfers any scalar property closed under finite sums and products
from these two kinds of tests. This is a means of composing families
using fixed input vectors. It proves the reduction on \(K\)-finite
inputs, with no assertion of density in a smooth topology.
