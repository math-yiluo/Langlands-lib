# Complete reducibility on the full parameter groups

`Langlands.Endoscopy.Parameter.completeReducibility` proves `CompleteReducibilityStatement`. For a common-closure extension $E$ of a $p$-adic field $F$, write $W$ for `weilSubgroup F E`. The two projections of `completeReducibility F E n` apply to an L-parameter and an A-parameter respectively. Both give invariant complements for the **full** action on the original complex coordinate space, in every dimension including zero.

## The Weil restriction

Transport the Weil action along `standaloneWeilEquiv F E` from the standalone Weil group of the intermediate field. This preserves the range of the representation, so `isSemisimpleRepresentation_iff_of_range_eq` transfers complete reducibility back. Continuity in the matrix group gives continuity of the endomorphisms by linearity of the coordinate identification. The criterion `localWeilContinuity` then gives finite inertia image.

For the transported representation $\rho$, let $t$ be the chosen geometric Frobenius of degree one. The subgroup

$$H=\ker\rho\cdot\langle t\rangle$$

has finite index. Indeed, for $x$ of degree $m$, the element $i=xt^{-m}$ lies in inertia. Choose an inertia representative $r$ for each of the finitely many possibilities for $\rho(i)$. Then $r^{-1}i\in\ker\rho$, hence $xH=rH$. Every operator from $H$ equals the image of a power of $t$. The operators commute, so `commutingSemisimplicity` turns the pointwise hypothesis into complete reducibility on $H$. The theorem `representationFiniteIndexRestrictionSemisimplicity` gives the result on the entire Weil group. The argument uses no boundedness of $\rho$.

## Adjoining an algebraic factor

Let the actions $\tau$ of a group $G$ and $\sigma$ of $\mathrm{SL}_2(\mathbb C)$ on $\mathbb C^n$ commute. Assume that $\tau$ is completely reducible and the entries of $\sigma$ are polynomial in matrix coordinates. Given a subspace $S$ invariant under both groups, choose a $G$-stable complement and let $P$ be the corresponding projection onto $S$. It commutes with $\tau$. The proof of `average` forms

$$Av=\int_{\mathrm{SU}(2)}\sigma(k)P\sigma(k^{-1})v\,dk$$

for Haar measure of total mass one. The compact group is the closed determinant-one subset of the unitary group. Polynomial entries give continuous orbits, and finite dimensionality gives continuous dependence of the operators. Thus the integrand is continuous and integrable. Each conjugate has image in $S$ and fixes $S$ pointwise. Passing $P$ through the integral gives $PA=A$, and mass one gives $A|_S=1$. Left invariance makes $A$ commute with $\sigma(k)$ for every $k$ in the compact group. Each $\tau(g)$ commutes with $P$ and the compact action, so also with $A$.

## Extending commutation to the complex group

For any vector $v$ and linear functional $\ell$, the function

$$s\longmapsto \ell(A\sigma(s)v)-\ell(\sigma(s)Av)$$

is regular by expansion in the coordinate basis. It vanishes on the compact group. The lemma `zero_upper` shows directly that such a function vanishes on every upper unipotent $U(z)$. For fixed $z$ put

$$x=\tfrac z4(1+it),\qquad y=\tfrac{\bar z}4(1-it),\qquad
C(t)=\frac{1}{1+xy}\begin{pmatrix}1-xy&2x\\-2y&1-xy\end{pmatrix}.$$

For real $t$, one has $y=\bar x$, the denominator is positive and $C(t)\in\mathrm{SU}(2)$. Substituting these entries in the defining polynomial and clearing denominators gives a univariate polynomial vanishing on all real arguments. It is identically zero. At $t=-i$ the denominator is one and $C(-i)=U(z)$. Linear functionals separate vectors, so $A$ commutes with the upper root group.

Conjugation by the compact Weyl element $w=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ gives the lower root group $L$. For $s=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ with $c\ne0$, the determinant identity yields

$$s=U((a-1)/c)\,L(c)\,U((d-1)/c).$$

If $c=0$ then $ws$ has nonzero lower left entry. Thus $A$ commutes with the whole complex group and its kernel is a complement stable under the product.

## The two applications

First apply `product` with $G=W$ and the Deligne action of an L-parameter. For an A-parameter, `AlgebraicA.restrictHom` specializes the Arthur variables to the identity, so the first conclusion applies to the restriction to $W\times\mathrm{SL}_2(\mathbb C)$. Applying the same specialization to `swapRep` supplies polynomial entries for the Arthur action. A second use of `product` gives the full A-parameter conclusion. The boundedness field of `ARep` is unnecessary for this argument.
