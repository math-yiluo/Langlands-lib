# Ordinary generic action for a signed word

`signedTableAction` proves `SignedTableActionStatement`. It applies the
ordinary Whittaker equation in the given parabolic model. The product
identity, residual packet data, general linear coordinates and Jacquet
hypotheses are inputs to this comparison, as in the statement. The module
also proves two public lemmas used elsewhere: `fixesGeneric_of_all` and
`ordinaryModel`.

## The inducing representation

Apply `signedResidualPacket` to the proper induction. It gives the residual
size and temperedness, the strict degree inequalities for all the general
linear blocks, and invariance on the residual Whittaker space under the
component representative multiplied by its packet sign. `signedBlockLines`
gives a Whittaker line at each block, involutivity of the descended twist
on its group, and invariance on that line. With `SignedLifts`, this
involutivity, the residual ECR2 identity and the product identity,
`LeviFactors.scalarAt_sign` identifies the extension on each class with the
signed tensor action multiplied by its packet sign. Multiplicity freeness
ensures that equal classes have equal pairings, as that lemma requires.

Fix any inducing Whittaker functional $\Omega$ on the tensor product of the
general linear tensor and the residual model. Fixing the residual vector
gives a functional on the tensor of general linear blocks. The inclusions
of the individual unipotent groups imply the required transformation law in
each slot. By `signedWhittaker`, this functional is invariant under the
signed permutation, including permutations of repeated factors. Fixing the
general linear tensor instead gives a residual Whittaker functional, by the
residual subgroup inclusion. On a pure tensor $b\otimes y$ the operator
`R.shifted` gives $q\,(Y.\mathrm{signed}(w)\,b\otimes\rho(\epsilon)y)$
with $q$ the packet sign. The first invariance removes the signed action
and the second removes $q\,\rho(\epsilon)$, so $\Omega$ is invariant under
`R.shifted`.

## Ordinary equation and comparison of Jacquet values

This is the private lemma `ordinaryFix`. Let $E$ be the returning
equivalence, $T$ the normalized operator, and $S$ their induced self-map.
Invariance of the inducing form under $E$ implies invariance under
$E^{-1}$. Write $L$ for the returning Jacquet functional $\Lambda_u$ pulled
back by the induced map of $E^{-1}$. Cancelling the two induced maps and
applying the ordinary equation gives $L S=\Lambda$.

In dimension one `jacquetValue_comp_map` gives $L=\Lambda$. The prescribed
nonzero $\Lambda$ spans the space, so every functional is a multiple of
$\Lambda$ and is fixed by $S$. For the second case, conjugate the cell,
measure and functional by the exterior involution $\delta$.
`outerJacquetTest` applied to that conjugate and $E^{-1}$ gives a section
$f$ with

$$
L(f)=\Lambda(f)\ne0,\qquad L(\rho(\delta)f)=\Lambda(\rho(\delta)f)=0.
$$

Here $\rho$ is the induced representation. The evaluations of the conjugate
functional use `Parabolic.conjFunctional_left` and $\delta^{-1}=\delta$.
In the private lemma `ordinaryTwo`, evaluation on $f$ and $\rho(\delta)f$
shows that $L$ and $L\rho(\delta)$ are independent. The dimension bound
makes them a basis. Evaluating $LS$ on these two vectors gives its
coordinates $(1,0)$, so $LS=L$. Equivariance of $S$ gives invariance of
the second basis vector as well.

## Passage to the table and to summands

The residual representative squares to one in either case of
`ResidualComponent`. Thus `shiftedRealization` supplies $E$, whose linear
map is `R.shifted`, and identifies $S$ with the given `R.selfMap` through
the parabolic model. By the previous section the inducing form is
invariant under $E$. `ordinaryModel` pulls back a functional along the
inverse model map and evaluates the ordinary comparison on the forward
image of a vector. A zero Whittaker space requires no realization.

Finally `fixesGeneric_of_all` applies to any indicated family of splittings.
Subtract the inclusion of a generic irreducible summand from its composite
with the self-map. If any projection of the difference is nonzero, that
projection is an isomorphism by irreducibility. It gives a left inverse of
the difference, so a nonzero Whittaker functional on the summand extends
along that difference. Every ambient functional annihilates the difference
by invariance, a contradiction. Summing the zero projections gives the
claimed equality on the summand.
