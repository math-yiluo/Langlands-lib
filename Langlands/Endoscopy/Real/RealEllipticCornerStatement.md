# From a principal section to alternating real planes

[Kaletha–Mezo, §6.9, p. 72, following (6.9.3)](https://arxiv.org/abs/2605.06922v1) use the noncompact imaginary simple roots of the chamber attached to the generic parameter. For the paired axes of type D, this motivates determining the signs of the real planes directly from the coadjoint limit in [Adams–Kaletha, Proposition 3.3.3 and Lemma 3.3.4](https://arxiv.org/abs/2409.13375v1). This module gives a matrix calculation of the signs conditional on the corner formula below. It does not identify packet members or prove that genericity gives the limit.

## A corner of an even power

Take $m>0$. Let $a$ be the first ordinary axis, of grade $m$, and $b$ its opposite, of grade $-m$. Put $u=1/(4m)$. `RealEllipticCornerStatement` asserts that if the matrix $T$ of a skew Lie element lowers grade by at most one and its designated negative simple entries are $u$, then

$$ (T^{2m})_{b,a}=2(-1)^m u^{2m}. $$

This is a derived assertion, stated here. For its motivation, every path contributing to this entry must lower grade by exactly one at every step. There is one axis of each nonzero grade and there are two axes of grade zero. The steps from the highest axis down to either of the middle axes give $m$ factors of $u$. The skew relation gives $m$ factors of $-u$ from either middle axis down to $b$. This also explains the factor two when $m=1$.

## Isolating a plane

Suppose $Q$ preserves the pairing and intertwines the diagonal frequencies with $T$. The frequencies on each pair are $-ik_j,ik_j$, where the ordinary $k_j$ are strictly decreasing and positive, and the final frequency is zero. Put $x_j=k_j^2$ and let $v_j$ be the real part of the product of the two entries of row $b$ of $Q$ on pair $j$. By the inverse formula for a paired isometry, each even power at $(b,a)$ is twice $(-1)^n$ times the sum of the corresponding products weighted by $x_j^n$. The grade bound makes this entry vanish for $2n<2m$. Using the displayed corner hypothesis, `moments` therefore gives

$$ \sum_j x_j^n v_j=0\quad (0\le n<m),\qquad \sum_j x_j^m v_j=u^{2m}. $$

`monic` proves the corresponding evaluation on a monomial times a product of linear factors by induction on the set of factors. Taking the monic polynomial with roots all $x_j$ except $x_i$, `isolate` gives

$$ v_i \prod_{j\ne i}(x_i-x_j)=u^{2m}. $$

There are exactly `position i` negative factors, where positions start at zero and end at $m$ for the zero frequency. Hence `mass_sign` shows $(-1)^{\mathrm{position}(i)}v_i>0$.

## Passage to a real toral representative

`Columns s Q` expresses that the second column in each pair equals the first column conjugated in the quasi-split real form and multiplied by the plane sign $s_i$. The row $b$ is fixed by the permutation of that real form, so $v_i$ is $s_i$ times a squared absolute value. It follows that $s_i=(-1)^{\mathrm{position}(i)}$. `Columns.mul` proves invariance of the column rule under real left translation. `Columns.rational` proves that the element with these conjugate eigenvectors and opposite imaginary eigenvalues is real.

`of_meets` applies the calculation when the differential represented by the toral element meets the coadjoint section. It assumes the corner and Killing assertions, the compatible matrix and torus data, a compatible principal triple, the strictly decreasing positive weights with their diagonal Killing dual, and the column rule for the representative. If $q$ gives the real translation from the section and $h$ gives the toral representative, use $Q=\rho(q^{-1}h)$. The section bounds and simple entries follow from the principal triple. Only these entries and bounds of `SectionData` are used. In particular this step requires no fixedness under the diagram involution.

`of_cone` obtains the intersection from `InCone` under the additional triple existence, real tangent and exponential assertions and the complex covering hypothesis. It uses `EllipticExponential.localCover` and `EllipticCone.InCone.meets`. The normalized column rule supplies reality, so the conclusion applies to every such representative of the specified differential.
