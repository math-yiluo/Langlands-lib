# The arrangement on the source Cartan

For the local elliptic chamber argument in Mœglin–Waldspurger, vol. 1,
I.5.2, proof of (3), pp. 122–123, this constructs a finite arrangement
from a measured Cartan in an ordinary connected real group.

`Source.roots` selects the positive roots $\beta$ for which the character
$\xi_\beta$ is one at the base point $x$. They are indexed once each by
`Fin` of the cardinality. `Source.Coordinates` consists of a surjective
real linear map $M$ from the Cartan Lie algebra of the zero group to a
normed space $U$, the condition that all selected roots are imaginary,
and continuous real forms $\ell_i$ with
$$
  \ell_i(MZ)=\operatorname{Im}\beta_i(Z).
$$
Evaluation of roots uses the inclusion in the full Cartan. For an elliptic
Cartan, `Source.coordinates` gives such data for any finite-dimensional
quotient in which all selected roots vanish on the kernel. It uses a
linear section and the fact that all elliptic Cartan roots are imaginary.

`Coordinates.walls` forms the arrangement. A root is nonzero on the
Cartan of the zero group, so its imaginary part is nonzero as a form.
A linear dependence with nonzero first coefficient would force the first
root to vanish on the kernel of the second. The result
`eq_or_eq_neg_of_forall_im_eq_zero` then identifies them up to sign,
impossible for distinct positive roots. This proves independence.

By `Coordinates.regular_iff`, for small $Z$ the cover point $x\exp Z$ is
regular exactly when $MZ$ avoids the walls. In one direction a vanishing
form preserves the corresponding character value one. In the other,
`chartRoot_eq_one_iff` detects singularity by a root already singular at
$x$ whose differential vanishes at $Z$.

At a simple wall point $v=MX$, every other selected root is nonzero on
$X$ by `Coordinates.transverse`. If the unique vanishing root is
noncompact imaginary, `Coordinates.rootRay` constructs the tangent root
ray used in `RootRay.exists_wall`. Otherwise `Coordinates.avoids` gives
the hypothesis of `Source.equal`.
