# The extension cut out by finite tame monodromy

Ngô, *Le lemme fondamental pour les algèbres de Lie*, (3.7.3) and the
paragraph following it on printed p. 47, uses that the geometric inertia
action through the Weyl group is tame. The choice of generator in §5.7 on
p. 102 describes its action on a root of the parameter. The statement here
isolates the field-theoretic step, independently of how the homomorphism is
obtained from a cameral lift.

Let $k$ be algebraically closed, $F=k((t))$, $\Omega$ its chosen separable
closure, and $I=\operatorname{Gal}(\Omega/F)$. For a homomorphism $\pi:I\to G$,
`monodromyField π` is the intermediate field $L=\Omega^{\ker\pi}$.
`TameFactorizationStatement` assumes $G$ finite with order nonzero in $k$
and $\ker\pi$ open for the Krull topology. Write $e=|\pi(I)|$. It asserts

* $e$ divides $|G|$, is nonzero in $k$, and is the finite degree $[L:F]$.
* There is $u\in\Omega$ with $u^e=t$ and $L=F(u)$. An element of $I$ belongs
  to the kernel exactly when it fixes $u$.
* There is a unique homomorphism from `TameInertia k` to $G$ whose composite
  with `tameProjection k` is $\pi$. The image of $\pi$ is cyclic.
* For any primitive $e$-th root $\zeta\in k$ and any $\sigma\in I$ satisfying
  `ActsBy k σ e ζ`, the element $\pi(\sigma)$ generates the image and has
  order $e$. Here `ActsBy` means multiplication by $\zeta$ on every $e$-th
  root of $t$ in $\Omega$.

The formulation comes from finite Galois correspondence and the Kummer
description of tame extensions of the geometric Laurent series field. In
particular the wild subgroup defined using all prime-to-characteristic roots
fixes the displayed $u$. A primitive rotation has orbit of length $e$ on $u$,
which accounts for the generator comparison even when the representation
has a proper image in $G$.
