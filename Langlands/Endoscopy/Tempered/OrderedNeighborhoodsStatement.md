# Ordered packet matching on rational exponential charts

`Langlands.Endoscopy.Tempered.OrderedNeighborhoodsStatement` relates the small group tests in the character comparison of AGIKMS, Appendix D.4, pp. 188–189, to the orbital equations for three Lie algebras. The same normalization gives a factor identity, simultaneous rays and a criterion for matching in the packet coordinates.

## Ordinary data and normalization

Take the field, affine groups and ordinary source hypotheses of [the simultaneous fiber comparison](OrderedFibersStatement.md). In particular \(F\) is a characteristic-zero nonarchimedean local field, \(K\) a characteristic-zero ultrametric normed algebraic closure with continuous field inclusion, and the groups are locally of finite type. The quasi-split and endoscopic groups are connected reductive. The ordinary context \(C\) carries the roots and has well-defined relative factors. The group data have auxiliary choices on the diagrams and an absolute factor \(\Delta\). The Lie data \(D\) have ordinary geometry and the comparison for kernels \(P,Q\) with common additive character. The source satisfies `P.IsKernel` and has compact-normalized stabilizer measures.

There are Lie data \(E\) with the rows and image relation of \(D\), whose factor is one nonzero scalar times the factor of \(D\). For all sufficiently small \(y\) on the endoscopic Lie algebra in the rows of \(E\), each \(x\) in its image and all exponential pairs \(h=\exp y,\ g=\exp x\) satisfy
\[
  \Delta(h,g)\,D_H(y)^{1/2} = E.\Delta(y,x)\,D_G(x)^{1/2},
\]
where the two discriminant factors denote `lieDiscriminantFactor`. The geometry and kernel comparison persist, and \(E\) has homogeneous factors, finite transversals and admissible cutoffs.

## Product tests

Use any scheme product presentation \(H\simeq L\times R\) with connected reductive factors and continuous linear coordinates \(e\) given by its differential. Use compact-normalized kernels \(A,J\) on the factors for the same additive character. The conclusion gives convergence on the factors and regularity of all representatives in the source row \(X\) and factor rows \(Y,Z\), indexed together by `FactorIndex K E e`.

Assume the action on the product is componentwise and the two factor Haar measures are right invariant. There is a family \(M\) of [tensor rows](../Generic/TensorSlices.md) with the product measure and distribution \(Y_a.\mathrm{value}\otimes Z_a.\mathrm{value}\) at each index \(a\). Whenever the regular orbit dimensions are constant with values \(d,r,s\), two conclusions hold.

* For any \(a\), \(c\in F^\times\) and \(n\in\mathbb N\), a common index \(b\) gives the three rows whose distributions are the rays from \(a\) at \(c,n\) with exponents \(d,r,s\).
* Use any three rational exponential charts defined at zero. Choose a table place, an ordered orbital description of its matching on tests supported on the identity components, and topological group isomorphisms \(b,c,f\) from the three rational groups to those components. Assume the three transfer data are normalized for the respective group measures, each label admits an [ordered row](OrderedCutoffStatement.md), and the [component comparisons](PacketChartStatement.md) hold. Then `OrbitalNeighborhoods` holds for \(X,M\), the source and product charts and exponents \(d,r+s\). Thus, for tests supported sufficiently near the identities, the group equations on all classes in the charts at one common scale imply packet matching. The source test is transported by precomposition with \(b^{-1}\). The target uses the ordered product coordinates from \(c,f\). Both tests are extended by zero for the packet equation.

The conclusion is conditional on the group row description and the indicated kernel and geometric hypotheses.
