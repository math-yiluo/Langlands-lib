# The ordinary parameter of a semisimple stable orbit

`parameterClasses` proves [`ParameterClassesStatement`](ParameterClasses.md)
for every [comparison of parameter spaces](ParameterPairs.md) on a common
chart over a number field. This is the stable-class map of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.1.2, pp. 751–756, in orbit coordinates. The proof uses the conjugacy
criteria of VII.1.1 (4), p. 750, and the realization and bijectivity of
VII.1.3, pp. 756–757. The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Identifying the two domains

`semisimplePointEquiv` preserves the underlying rational point in both
directions. For a geometric Borel pair whose subgroup images are stable,
[`CompactClasses.semisimple_of_quasi`](../TwistedElliptic/EllipticFinitenessProof.md)
gives automorphisms of the Borel and torus commuting with their inclusions
and the twisted adjoint action. Conversely, each such square expresses
the transported inclusion as the original inclusion precomposed with an
isomorphism. `SubgroupFunctor.range_iso_comp` gives equality of the two
images on all test schemes.

Both domains use the same stable transporter condition. By
[`stableConjugacy`](../TwistedElliptic/StableConjugacyProof.md), stable
conjugacy is an equivalence relation. Hence stably conjugate points have
equal orbits by symmetry and transitivity. Conversely, if the orbits agree,
the second point belongs to the first orbit by reflexivity. This proves
`orbitClass_eq_iff`. In `stableOrbitEquiv` the two implications respectively
let the orbit map descend through `Quot` and prove its injectivity. Every
orbit has a representative by the definition of `Space.Class`, and the
inverse point equivalence gives a representative in `MW.Semisimple`.

## The embedding and its values

Write $e$ for `stableOrbitEquiv` and $\Phi$ for `C.phi`. The embedding is

$$
  \chi_{\rm desc}(O)=\Phi\bigl(\chi_{\rm ord}(e^{-1}(O))\bigr).
$$

Injectivity follows from [`ordinaryParameters`](OrdinaryParametersProof.md)
and the two equivalences. At $O=e(c)$ the formula reduces to
$\Phi(\chi_{\rm ord}(c))$. Thus $z$ belongs to the image exactly when
$\Phi^{-1}(z)$ belongs to the image of $\chi_{\rm ord}$, with witnesses
related by $e$. This also compares parameters with empty rational fibre.

For a point $r$, `ordinaryParameters` identifies $\chi_{\rm ord}([r])$
with the class of $p$ in either of two situations. The pair $p$ may be
associated to any ordinary prenorm of $r$, or it may be the positive
readout at a prescribed transporter. In both cases `C.phi_mk` sends this
class to `(C.pair p.val).classOf`. For two readouts, `ordinaryParameters`
identifies stable conjugacy with based conjugacy. On positive pairs,
[`mwParameters`](../TwistedElliptic/MWParametersProof.md) identifies based
conjugacy with conjugacy and hence with conjugacy modulo local Weyl
corrections. `C.related` translates this last condition into `Related`.

Suppose now that $G$ is quasi-split and the twist is geometrically inner.
For each positive $p$, `ordinaryParameters` gives $r$ with `MW.Realizes p r`.
Choose an ordinary prenorm of $r$ by `prenormExistence`. Then
`MW.Realizes.associated` makes the same $p$ associated to this prenorm,
so the first evaluation formula gives the required value while retaining
the realization witness. Finally `ordinaryParameters` gives bijectivity
of $\chi_{\rm ord}$ under the same hypotheses, and composition with the
two equivalences gives bijectivity of $\chi_{\rm desc}$.
