# Parabolic descent with the quotient discriminant

`EquisingularDescentStatement` extends the regular change of variables of
Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), III.3(d), pp. 49–50, to a Lie centralizer inclusion. The
compact coefficient allows the transforms of III.3(f), p. 50. Use the
quotient discriminant of I.5, p. 45.

Work with a rational parabolic chart of a connected reductive group $G$
over a characteristic-zero nonarchimedean local field. Let $L$ be its
Levi, $U$ its unipotent radical and $K$ the compact subgroup in the chart.
Write $i$ for the Levi inclusion and its differential. Assume a nondegenerate
symmetric invariant pairing on the ambient Lie algebra. The statement uses
`OrbitalDiscriminantStatement`, `OrbitalRadicalStatement` and
`EquisingularDisplacementStatement` for the quotient determinant and the
relative Haar normalization, `ParabolicDisplacementStatement` for the closed
embedding by addition, and `ParabolicTestStatement` for the test transforms.

There is one additive Haar measure $dN$ on $\mathfrak u$ satisfying
`EquisingularMatches` for the prescribed $du$. For any family of locally
constant complex functions $w_x$ on $K$ there are linear transforms of
Schwartz–Bruhat tests, with absolutely convergent formula
$$
 (T_x f)(Y)=\int_{K\times\mathfrak u}
   f(\operatorname{Ad}(k^{-1})(iY+N)) w_x(k)\,dk\,dN.
$$
The family satisfies `IsParabolicTransform` and `UniformTestPeriods`.
Thus tests with a common open subgroup of periods give outputs with a
common open subgroup of periods, uniformly in $x$.

For `LieParabolic.EquisingularDescends`, take $z\in\mathfrak l$ with
$\ker(\operatorname{ad}(iz))\subseteq i\mathfrak l$. Denote by $A,B$ the
full rational stabilizers of $z,iz$ respectively. Suppose $dg$ is the
pushforward of $dl\,du\,dk$ under $(l,u,k)\mapsto i(l)uk$, and $i$ induces
a topological group isomorphism $A\simeq B$ preserving stabilizer Haar
measures. Use the compatible left quotient measures. Suppose complex weights
on the quotients satisfy $v([i(l)uk])=b([l])w_x(k)$. With $h$ the real
half-discriminant modulo the generalized kernel, the identity is
$$
 h(iz)\int_{B\backslash G(F)} f(\operatorname{Ad}(g^{-1})iz)v([g])\,d[g]
 =h(z)\int_{A\backslash L(F)} (T_x f)(\operatorname{Ad}(l^{-1})z)b([l])\,d[l].
$$
The conclusion has two parts.

* If the ambient integrand is almost everywhere strongly measurable and
  the Levi integrand is integrable for **every** Levi test in place of
  $T_x f$, then the ambient integrand is integrable.
* Integrability of the ambient integrand implies integrability of the
  displayed Levi integrand and the displayed equality.

The first implication follows by applying the pushforward to the norm,
using the transform with $|w_x|$ and $|f|$. The second uses the pushforward
with $w_x$ and $f$ and cancellation of the positive half-discriminants.
