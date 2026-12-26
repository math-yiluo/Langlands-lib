# Restricting characters between fixed Levi flats

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.7 (9)–(11), pp. 202–203, groups the roots contributing to a coefficient
by their restrictions to a smaller center. The root coordinates here are those
of `FixedRootCoordinates`, motivated by the integral spans and real root spaces
of II.3.1, p. 276. The matrix and projection argument below give an internal
realization of the restriction in `LeviRootDescent`.

## One matrix for the two restrictions

Let $M$ be an invariant cut and $L$ an element of its Levi interval. Denote the
two fixed flats by $U_L\subseteq U_M$, and the images of the absolute character
lattice by $\Lambda_L$ and $\Lambda_M$. Choose integral bases $b_i$ of
$\Lambda_M$ and $c_k$ of $\Lambda_L$. For each $b_i$ lift it to an absolute
character and let `Characters.matrix` be the array $T_{ik}$ of coordinates of
its image on $U_L$ in the $c$ basis.

For every absolute character its two Riesz vectors have equal pairing with
all of $U_L$. Their difference therefore lies in the relative space
$U_M\cap U_L^\perp$. The vector on $U_L$ is perpendicular to that relative
space, so it is exactly the projection of the first vector to the orthogonal
complement of the relative space (`projection_image`). Applying this to the
chosen lifts and summing gives `projection`. For any integral tuple $\alpha$
the projection of $\sum_i\alpha_i b_i$ is
$\sum_k(\sum_i \alpha_i T_{ik})c_k$. Injectivity of `combine` in the second
basis identifies the coordinates of every restricted absolute character
(`pull_image`), independently of the lifts.

## Application to descent

Assume the ambient relative roots form a root set. Each character in the first
root list comes from an absolute root. If its projected vector is nonzero,
that same root supplies its image in the second root list (`pull_mem`). For
an induced family with center map `torusMap T` and this second root list,
`partner_characters` uses `Row.avoid` to ensure nonvanishing for the roots of
every contributing partner. Evaluation after the center map is evaluation of
`pullChar T` by `eval_torusMap`.

For a row, distribution and Levi $R$, `InvariantCut.images` forms the finite
image of the indices in $R$ under restriction of their characters. It retains
the zero character if present. It gives `Row.Images` with the indicated
projection and evaluation equalities, requiring membership in the second
root list only for nonzero vectors. The induced family and target scalars
are inputs. This construction does not establish the centralizer coefficient
identities.
