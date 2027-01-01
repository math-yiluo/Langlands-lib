# The projected central character on nilradical homology

This internal deduction concerns the lower homology test for the comparison
of summands in Vogan, *Representations of Real Reductive Lie Groups* (1981),
Theorem 6.6.15, printed pp. 420–421. It explains one source of the
finite-dimensional image condition of `first_nilHomology_of_no_eigenvector`.

For a theta-stable parabolic $Q$ with Levi inclusion $j$ and nilradical
$\mathfrak u$, `ProjectsCenter` means that an algebra map $p$ from the
ambient enveloping center to the Levi enveloping center satisfies
$$
z-U(j)(p(z))\in\mathfrak u U(\mathfrak g)
$$
for each central $z$. This is the unshifted right ideal congruence of
`thetaParabolicCenterProjection`. For any parabolic Lie map from an
intermediate module to a module killed by $\mathfrak u$ in the same
universe, `center_projection_apply` identifies applying $z$ before the
map with applying $p(z)$ afterwards. Indeed, each generator $Y a$ of the
right ideal acts into the kernel of the map, and the map intertwines
the enveloping actions of the Levi.

Let the ambient group be of inner type, and let $X$ have infinitesimal
character $\psi$. On the intermediate resolution of the restriction of
$X$, the operator $z-\psi(z)$ is a pair endomorphism in each degree. The
proof uses the central difference operator of `ZuckermanInfinitesimalCharacter`.
Naturality makes these operators a chain map inducing zero on $X$. By
projectivity `nullAt_of_aug` applies in every degree. Restricting to the
parabolic and taking coinvariants, `coinvariant_boundary_of_nullAt` sends
representatives of cycles to boundaries under this difference. Applying
`center_projection_apply` to the quotient map identifies the resulting
difference with the action of $p(z)$ minus $\psi(z)$ on cycles.

Naturality for cycle inclusion and homology projection now gives
`nilHomology_center`. In every degree $p(z)$ acts by $\psi(z)$ on
homology. If $p$ is module-finite, `VoganCenterAction.finite_range`
therefore yields `finite_nilHomology_center`, finite dimensionality of
the image of the whole Levi center. This does not require homology
itself to have finite dimension.
