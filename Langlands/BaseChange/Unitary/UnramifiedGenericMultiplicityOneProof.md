# Generic uniqueness of unramified principal series intertwiners

`unramifiedGenericMultiplicityOne` proves `UnramifiedGenericMultiplicityOne` for every rational Borel and root model in the statement. Write \(P=TU\) for the Borel with torus \(T\) and radical \(U\), and \(I(\xi)\) for normalized induction. For each unramified \(\chi\) the proof constructs a sequence \(\xi_j\to\chi\) pointwise on \(T\). At every term any nonzero intertwiner from \(I(\xi_j)\) to a specified Weyl translate spans that space of intertwiners. This gives no existence assertion for a nonzero map.

## Source and approach

William Casselman, *The unramified principal series of p-adic groups I. The spherical function*, Compositio Math. **40** (1980), 387–406, recalls Frobenius reciprocity in the proof of Proposition 2.6 on printed p. 396 and states the uniqueness up to scalar for regular characters at the start of §3 on printed p. 397, before Theorem 3.1. The sequential formulation is derived. The proof here obtains the needed uniqueness directly by separating the weights of a filtration. It can therefore leave the Haar measure factors in the weights and does not need to identify the resulting generic set with the regular locus.

## Bruhat orbits and the Jacquet module

The rational point identification transports the Hausdorff, second countable and nonarchimedean group structures to \(G\). The nonarchimedean property follows from local profiniteness by van Dantzig's theorem. Compactness of the rational parabolic quotient gives compactness of \(P\backslash G\). The radical theorem on rational points puts each compact subset of \(U\) inside a compact subgroup, and the continuous projection in the Borel decomposition gives continuity of \(P\to T\).

In `representatives`, the cocharacter defining the Borel and the centralizer description of the torus allow `rationalBruhat` to be transported to \(G\). Choose a normalizer point for each relative Weyl element and take the inverse of its image in \(G\), denoted by \(x\). Thus the double cosets \(Px^{-1}P\) are enumerated bijectively, as required by `classifiedRepresentatives`. The classes \([x]\) in the model Weyl group are distinct by the relative Weyl equivalence and injectivity of inversion.

The relative Weyl group is finite. In `fromOrbits` an ordering of the finitely many orbits gives the Jacquet support filtration of normalized induction. Twisting the normalized Jacquet functor by the half modulus and transporting along the induction and Jacquet identifications gives a filtration of the ordinary coinvariants \(I(\xi)_U\).

For the orbit indexed by \(x\), `jacquetOrbitIso` expresses the graded piece using compact induction from the stabilizer and coinvariants by the kernel of \(P\to T\). The compact subgroup property of \(U\) supplies the compact open cover used by `splitKernelCompactCoverEquiv`. This equivalence reduces the space to coinvariants of the coefficient line under the intersection of the stabilizer with the kernel. Hence the class of \(1\) spans, even if the quotient is zero. The coefficient projection on \(t\in T\) gives \(x^{-1}tx\). With \(h\) the half modulus and \(r_x\) the complexified `splitKernelHaarRatio`, `orbitWeight` computes the action on this generator by
\[
 a_{x,\xi}(t)=c_x(t)\,\xi(x^{-1}tx),\qquad
 c_x(t)=h(t)h(t)^{-1}r_x(t)h(x^{-1}tx).
\]
The first two factors arise from the two twists. Only nonvanishing and independence of \(c_x\) from \(\xi\) matter below.

## Separating the weights

Let \(v:T\to L\) be the valuation in additive lattice notation. For each pair of distinct labels \([x],[y]\), `separate` chooses \(t\) such that \(v(x^{-1}tx)\ne v(y^{-1}ty)\). Indeed, equality for every \(t\) would imply equality of the inverse Weyl actions on all of \(L\) by equivariance and the uniformizer section. Faithfulness from `unramifiedRelativeWeylReflections` rules this out.

For each chosen pair of lattice points the difference of evaluations on \(\operatorname{Hom}(L,\mathbb R)\) is a nonzero linear functional, as witnessed by a coordinate projection. Finite avoidance over \(\mathbb R\) gives one additive \(d:L\to\mathbb R\) on which all these differences are nonzero. Put
\[
 \xi_s(t)=\chi(t)\exp(s\,d(v(t))),\qquad s\in\mathbb R.
\]
This is unramified since the level lies in the valuation kernel. At a chosen witness the two weights have the form \(a e^{s p}, b e^{s q}\) with nonzero complex constants and distinct real slopes. If \(a\ne b\), continuity separates them near zero. If \(a=b\), injectivity of the real exponential separates them for every nonzero \(s\). Finiteness gives simultaneous separation on a punctured neighborhood of zero. Taking a tail of a sequence tending to zero there gives the desired pointwise convergence and distinct weight functions at each term.

## From functionals to intertwiners

For an intertwiner \(A:I(\xi_j)\to I(\psi)\), `evaluation` sends \(v\) to \((Av)(1)\). Induction covariance makes this functional \(U\)-invariant and gives the weight \(b(t)=h(t)\psi(t)\) on ordinary coinvariants. Right translation recovers \((Av)(g)\) by evaluating the functional on the class of \(g\cdot v\). Consequently the functional determines \(A\).

Choose a lift of each graded generator in its filtration step. A nonzero functional of weight \(b\) must be nonzero on some lift with weight label \(b\). Indeed, as long as it vanishes on the previous step it factors through the next graded piece there. A nonzero value on the generator then forces equality of weights by equivariance, and a zero value implies vanishing on the whole step. Induction proves the claim. Distinctness of the labels leaves just one possible such lift. Subtracting a scalar multiple of the first functional from any second one to kill this value forces the difference to vanish by the same argument (`uniqueFunctional`). Translation now gives the scalar multiple identity for the intertwiners. This argument works for every unramified target \(\psi\), hence in particular for the specified Weyl translates.
