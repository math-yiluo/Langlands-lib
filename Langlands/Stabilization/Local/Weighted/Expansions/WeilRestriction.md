# Exact sequences and the common measure factor

`WeilRestrictionStatement` gives a criterion for the `CommonFactor`
used in `CentralizerRestriction`. Its origin is the choice of Haar
measures in Mœglin–Waldspurger, volume I, III.2.4, pp. 326–327, following
the quotient bijection in III.2.3 (3).

Let $i:G\to H$ be a closed embedding with image the kernel of a continuous
homomorphism $q:H\to D$ to an abelian group. Take closed stabilizers
$Z=i^{-1}(T)$ and $T\subset H$ with the indicated orbit measures. Assume
that $q(T)=D$, as follows from III.2.3 (1) for full centralizers. The
groups are locally compact, Hausdorff and second countable, with Borel
measures. The Haar measure on $H$ is also right invariant, as are the
stabilizer measures in `OrbitMeasure`.

Fix a Haar measure on $D$. For the ambient sequence `LevelVolume` asks
for a single compact open subgroup $K\subset H$ satisfying
$$
  \operatorname{vol}_H(K)=
    \operatorname{vol}_G(i^{-1}K)\operatorname{vol}_D(qK).
$$
Impose the corresponding normalization on one compact open subgroup
of $T$ with $Z$ in place of $G$ and the same measure on $D$. These
conditions express compatibility of the chosen scales. They are additional
data when the ambient and orbit measures have already been fixed.

The conclusion supplies one measure space $(Y,\rho)$ and a measurable
map $a:Y\to T\subset H$ with $(q\circ a)_*\rho=dD$. The products
$a(y)i(x)$ cover $H$, and integration in these coordinates gives both
the Haar measure on $H$ from $dG$ and the Haar measure on $T$ from $dZ$.
This form allows multiple representatives of a torus point. It can also
be used for other closed subgroups when the same surjectivity and volume
conditions hold.
