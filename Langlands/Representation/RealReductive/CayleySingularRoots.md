# The number of roots vanishing at a Cartan element

For a Cartan subalgebra $\mathfrak h$, `singularCartanRoots` is the finite
set of roots vanishing at $X\in\mathfrak h$. Both signs are included.

For a theta-stable Cartan, `finrank_ker_ad_eq_rank_add_card` computes the
complex dimension of the kernel of $\operatorname{ad}(1\otimes X)$ as
the rank of the Lie algebra plus the cardinality of this set. Expand a
centralizing vector in the basis of `cartanRootFrame`. The coefficients
outside the vanishing weights are zero by linear independence. Conversely
every vector of a vanishing weight centralizes $1\otimes X$. Independence
of the weight spaces makes their dimensions additive. The zero weight
space has the dimension of the Cartan by `finrank_cartanRootSpace_zero`,
which is the rank by `finrank_cartan_eq_rank`. The other spaces have
dimension one by `finrank_cartanRootSpace_eq_one`.

In particular two theta-stable Cartans containing the same element have
the same number of vanishing roots. `cover_singularCartanRoots_of_eq`
uses an upper bound of $n$ pairs on the first Cartan. On the second,
suppose $n$ vanishing roots $\beta_i$ have test vectors $U_i$ with
$\operatorname{Im}\beta_j(U_i)=2\delta_{ij}$. These evaluations separate
all $2n$ signed labels. Their image is therefore the entire set of
vanishing roots on the second Cartan. This argument lets one check
coverage after a change of Cartan without transporting the other roots.
