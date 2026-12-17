# Real exponentials and local saturation of the principal section

The local argument in Adams–Kaletha, [arXiv:2409.13375v1](https://arxiv.org/abs/2409.13375v1), Lemma 3.3.4, uses the action of real points on the affine section at its nilpotent base point. Here the vector representation gives a matrix model of that action in type D. The real involution on matrices is complex conjugation with simultaneous permutation of the two indices by `realIndex m`.

`RealEllipticExponentialStatement` states that for every $m$ and every real skew element $X$ on $m+1$ pairs, the matrix exponential of $X$ preserves the pairing of opposite axes, has determinant one and is fixed by the real involution. This elementary matrix assertion is stated here. It comes from the skew relation relative to the pairing, the trace-zero condition and the real coefficients of the exponential series.

## Lifting real exponentials

For $m>0$, `Covers` requires surjectivity onto the special isometries over $\mathbb C$. In the presence of `VectorTorus`, the difference between lifts belongs to the image of the kernel of the torus projection. Its nonidentity element, if present, must take the value $-1$ on the half sum of the axes and $1$ on the ordinary axes. These values determine the torus point. Conjugation preserves the kernel, so its image is central, and the kernel has exponent two. Thus `same_square` shows that lifts of the same matrix have equal squares.

Under the matrix exponential assertion and the given compatible real action, `lift_exp` takes a complex lift of $\exp(X/2)$. Its real conjugate has the same matrix, so the square of the lift is real and maps to $\exp X$. This uses no surjectivity hypothesis on real points.

## Local covering and the coadjoint limit

In `saturation`, let $R,C$ be real subspaces of a finite dimensional real normed algebra, and choose a complement $B$ to $R$. For $X\in R$, $Y\in C$ and $b\in B$, consider

$$\Phi(X,Y,b)=\exp(X)(f+Y)\exp(-X)+b.$$

Its strict derivative at zero sends $(X,Y,b)$ to $Xf-fX+Y+b$. If the first three terms together attain every element of $R$, the derivative is surjective. The neighborhood mapping theorem then gives a neighborhood of $f$ in the image. Assuming the conjugated element belongs to $R$, every output in $R$ forces $b=0$ by disjointness.

`localCover` specializes this to the real skew algebra and the real centralizer of the raising element $E$, with $f$ the lowering element. `RealEllipticConeStatement` supplies the tangent hypothesis. A compatible principal triple, the lifted exponentials, the matrix realization and the compatible actions give stability under conjugation and identify the output as a real translate of a point of $f+\ker(\operatorname{ad}E)$.

Finally `twisted` uses `InCone.meets` and `Meets.twisted`. Under the stated Killing, singular-section, triple, tangent and exponential assertions, the lemmas and group data of `EllipticVector`, the covering and opposite-cell hypotheses and the conditions on the toral representative and its conjugate, `InCone S D` implies `Trivial` for a word enumerating the positive coroots. The passage uses $i(-iH)=H$ to express the differential as the Killing dual of $i$ times a real element. Establishing the cone limit from genericity in Proposition 3.3.3 is a separate representation-theoretic question.
