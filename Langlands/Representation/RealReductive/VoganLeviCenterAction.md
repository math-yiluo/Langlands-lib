# The Levi center on the complex of nilradical coinvariants

This is an internal step toward comparing the summands in Vogan,
*Representations of Real Reductive Lie Groups* (1981), Theorem 6.6.15,
printed pp. 420–421. It supplies the chain operators in `first_nilHomology`
from explicit assumptions on the infinitesimal characters.

For a parabolic pair module $T$, `leviCenterAction` restricts its Lie action
along the Levi section, extends to the enveloping algebra and restricts to
its center. Every pair map intertwines these actions by the enveloping
algebra property `VoganLieResolution.intertwines_lift`.

Suppose the ambient group is of inner type. The Levi is then of inner type
by `levi_isInnerType`. Its compact factor fixes every central element under
the enveloping adjoint action. Thus `rep_lift_eq` on `onLevi` gives
commutation with the compact action. Centrality gives commutation with the
Levi Lie algebra. If the nilradical acts trivially, the splitting
`exists_levi_add_nil` extends this commutation to the whole parabolic.
Consequently each central element acts by a pair endomorphism on each term
of the nilradical coinvariant complex. Naturality for the differentials
gives the chain endomorphism `nilCenterEnd`. Naturality for cycle inclusion
and projection to homology shows that if it acts by zero on homology in a
given degree, it takes cycles there into boundaries.

`first_nilHomology_of_no_eigenvector` uses the injective resolution of the
standard input, its right adjoint complex, the representative $Y$ of degree
$n$ cohomology, exactness in degrees below $n$, and a nonzero test map
$X\to Y$ as in `first_nilHomology`. Assume that the **determinant-twisted**
standard input has Levi infinitesimal character $\chi$. In each degree
$m<n$ assume that the image of the Levi center on nilradical homology of
$X$ is finite dimensional and that there is no nonzero simultaneous
$\chi$-eigenvector. `VoganCenterAction.separates_iff` gives a central
element, possibly depending on $m$, that annihilates this homology and
has value one under $\chi$. By naturality, precomposition by its action
in degree $n$ fixes every map to the input. Thus `first_nilHomology`
gives a nonzero pair map from degree $n$ homology to the input.
