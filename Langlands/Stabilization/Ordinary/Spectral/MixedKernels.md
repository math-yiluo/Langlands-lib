# Mixed local tests on the inducing height subgroup

This construction addresses test separation for the level characters of Arthur, *A stable trace formula I*, §3, pp. 38–39, and the finite inducing rows in §6, pp. 88–89, (6.6). It derives trace interpolation for a family of projected convolutions from local kernel properties and explicit hypotheses at the level.

## Local factors

`KernelRank.Factors` specifies a compact subgroup $H_v$ of the point group and middle functions $b_{v,i}$. Their span must form a separating conjugation-closed algebra, nonzero at the identity and closed under left translations. The involutions $b_{v,i}^*(x)=\overline{b_{v,i}(x^{-1})}$ must have finite-dimensional left $H_v$-orbit spans.

`Factors.atPlace` constructs such factors for the place groups of an affine group scheme locally of finite type over a number field. It takes a real reductive realization at every infinite place and a compact open subgroup at every finite place.

* At an infinite place it uses `rightSpace` and the maximal compact subgroup of the realization. The results of `ArchKernels` give the algebra, translation and finite-type assertions.
* At a finite place the actual point group is totally disconnected by `placeGroupPoints_totallyDisconnectedSpace`. Use all Schwartz–Bruhat functions and the given compact open subgroup. Inversion and conjugation preserve the test space, so `schwartz_finite` applies to each involution.

## Level interpolation

Take any such family on the places of a level. In the local height subgroup $D$ let
$$
 H=D\cap\prod_v H_v,\qquad k_j(x)=\prod_v b_{v,j_v}^*(x_v).
$$
`subgroup_compact` proves compactness of $H$ by pulling the product back along the closed embedding of $D$. Closedness here follows from local compactness supplied by the level measures.

`Factors.Realization` assumes inversion invariance of the domain Haar measure, admissibility of the restriction of each unitary level class to $H$ in the sense of `IsAdmissibleGKModule`, and lifting to global norm-one tests after central projection and extension of $k_j*b*k_j^*$ for every compactly supported continuous $b$. The construction `Realization.level` uses these inputs and `LocalTypes.level`, which obtains finite rank from the finite local types and admissibility.

`Realization.middle_apply` computes the involution of $k_j$ as $\prod_v b_{v,j_v}(x_v)$. Thus the product theorems for `KernelAlgebra` apply to the middle functions on $D$ by injectivity of the inclusion. With traceability at every level class, `Realization.interpolate` applies `LevelKernel.interpolate_adjoint` and realizes arbitrary complex values on any finite list of classes in the span of the projected tests with $b=k_i^*$. It does not establish the realization hypotheses or transfer of those tests.
