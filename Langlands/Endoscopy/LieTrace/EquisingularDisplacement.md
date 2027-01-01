# A common radical measure at equisingular Lie elements

`EquisingularDisplacementStatement` gives the change of variables for
Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), III.3 (1), (d), p. 49 and (f), p. 50. It uses the
discriminant of I.5, p. 45. The statement assumes the quotient discriminant
laws `OrbitalDiscriminantStatement` and the radical determinant comparison
`OrbitalRadicalStatement`.

Consider rational Levi coordinates over a characteristic-zero
nonarchimedean local field. Write $i$ for the inclusion of the Levi Lie
algebra and $\mathfrak u$ for the radical Lie algebra in the ambient
algebra. Assume a nondegenerate symmetric invariant pairing on the latter
ambient algebra. Put
$$
 h(X)=\left|\det(\operatorname{ad}X\mid
   \mathfrak g/\ker(\operatorname{ad}X)^\infty)\right|^{1/2},
$$
using the residue-normalized absolute value and the Lie algebra containing
$X$. This is `orbitalAbsFactor`. The denominator space is the generalized
zero eigenspace. For $z$ in the Levi algebra `LieCentralizerInLevi` means
that $\ker(\operatorname{ad}(iz))$ lies in the image of $i$.

There exists a single additive Haar measure $dN$ on $\mathfrak u$ with
the following property (`EquisingularMatches`). For every such $z$ and
every rational Levi point $l$, set $Z=i(\operatorname{Ad}(l^{-1})z)$. Then
as measures on the ambient Lie algebra,
$$
  (u\mapsto\operatorname{Ad}(u^{-1})Z-Z)_*du
  =\frac{h(z)}{h(iz)}(\mathfrak u\hookrightarrow\mathfrak g)_*dN.
$$
Here $du$ is the prescribed Haar measure from the parabolic chart. The
conclusion fixes the relative scale needed for descent and makes no claim
about a separate normalization by an exponential map.

In the regular displacement calculation the maximal torus hypothesis
supplies the determinant on the radical. For this extension, the signed
square formula gives the same Jacobian with $h$ on both Lie algebras,
including elements with a nonzero nilpotent part. Homogeneous coordinates
on the unipotent radical then allow a single normalization for all $Z$.
