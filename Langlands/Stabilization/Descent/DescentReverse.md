# The reverse inclusion for the descent image

This is the comparison at the end of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VII.7.7, pp. 890–894, with
the three coordinates of VII.7.6, pp. 881–884. The conclusion about
the image is conditional on the existence of the lifts.

First, suppose a family of fixed points $f_v$ represents $q$ in $Q_2$
by the local pairs and restricted product of `DescentAdelic.Represents`.
If the fixed quotients of a `Choice` are $f_v\pi_v(h_v)g$, where
$h_v$ are local fixed lifts and $g$ is a global fixed point, the
second component of the choice is $q$. Here and below, global points
in local equalities are understood via base change.

For the joint comparison use a number field and the first group
`TwistedElliptic.Adelic.First T` with the hypotheses on the maps, diagonal
centre and joint injectivity of localization of `DescentFirstStatement`. Thus
$G$ is an affine group scheme locally of finite type and $T$ a
commutative group scheme, modelling the barred cover and torus.
The ambient group $H$, subgroup $I$, cover $S\to H$ and the maps
of complexes defining $Q_2$ are supplied separately. The index type
$V$ runs over all places. Model $Q_3$ by a product of commutative
groups $W_v$, using trivial factors at the distinguished places.
Supply sets $K_v$ of compact representatives in the local ambient
groups and maps $\kappa_v:K_v\to W_v$. The choice of these sets
and maps is an input without topological requirements.

Assume $q_\infty$ on classes is computed by projecting the triples of
`Representatives`, with third coordinate given by the images of their
chosen compact representatives. For each triple $q$ projecting into
$\ker q_0$, assume there are lifts $k_v$ of $q_{3,v}$ and a representative
$r$ using these same $k_v$ with the data of `DescentReverse.Lifts`.
These data consist of

* the point $m$ and cochains $\alpha,\beta$ with the diagonal relation of p. 891,
  the central coset condition on the boundary of $Y$, and a global
  representative $y=JYg$ with boundary in $Z(I)$, where
  $J$ is the image of $\pi(j)\zeta$ with $\zeta\in Z(I)$,
* a cocycle obtained by projecting $\beta$ representing $q_1$, and
  an adelic torus class giving the first coordinate of $r$ via the
  local connecting representatives of `DescentFirst.Place.Represents`,
* fixed points $f_v$ representing $q_2$, local fixed lifts $h_v$, and
  elements $i_v$ with $Y=i_vk_vf_v\pi_v(h_v)$ as in (14). The local
  element decomposed in the choice for $r$ is $Ji_vk_v$.

The conclusion is $\ker q_0\subseteq\operatorname{im}q_\infty$.
The maps on the quotient and the arithmetic construction of these
representatives are hypotheses. The other inclusion is separate.
