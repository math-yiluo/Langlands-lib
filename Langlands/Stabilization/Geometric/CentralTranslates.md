# The index group of central translates and the translates of tests

The source is James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), §2, p. 16. Let
\(Z(G)_{V,o}\) be the group of rational central elements that are bounded
at every place outside \(V\). For \(z\in Z(G)_{V,o}\) and a test \(f\) on the
height domain \(G^Z_V\) Arthur sets \(f_z(x)=f(zx)\). He defines
\(I_{z,\rm unip}(f,S)=I_{\rm unip}(f_z,S)\) and its endoscopic and stable
analogues for \(z\) in the group
\(Z(G)^-_{V,o}=Z(G)_{V,o}Z_V/Z_V\), which acts discontinuously on
\(\overline G_V=G_V/Z_V\).

The objects used are the following. The centre `GlobalCentre G`, its
localizations `GlobalCentre.atIndices` in the tuples of local components of
\(G_V\), and Arthur's \(Z(G)_{V,o}\) as `GlobalCentre.boundedOutside V` are in
`Langlands.Stabilization.Geometric.KGroupCentre`. The translation
`GlobalCentre.translateDomain` of the height domain, the linear map
`GlobalCentre.translateLinear` and the condition
`GlobalCentre.TranslationInvariant` on a space of functions on the height
domain are in `Langlands.Stabilization.Geometric.KGroupCentreHeight`. The
test spaces `GeometricTests`, with their \(\zeta_V^{-1}\)-equivariance
`GeometricTests.equivariant`, are in
`Langlands.Stabilization.Geometric.DistributionBasis`. The central torus `Z`
with `GlobalCentralTorus.embedAt` and the character `ζ.onPlaces V` on
\(Z_V\) are in `Langlands.Stabilization.Geometric.CentralCharacter`.

## The index group

Fix the centre `Q : GlobalCentre G` and the central torus `Z`.

- `GlobalCentre.torusKernel Q Z V` is the subgroup of
  \(Z(G)_{V,o}\) of elements that act on every component of \(G_V\) by an
  element of \(Z_V\). This is the kernel of the action of \(Z(G)_{V,o}\) on
  \(G_V/Z_V\). The element of \(Z_V\) is allowed to depend on the component.
- `GlobalCentre.BoundedQuotient Q Z V` is the quotient of \(Z(G)_{V,o}\) by
  this kernel, that is, Arthur's \(Z(G)^-_{V,o}=Z(G)_{V,o}Z_V/Z_V\) as the
  image of \(Z(G)_{V,o}\) in the transformations of \(G_V/Z_V\). The Library
  has no commutative group instance on rational points of the centre, so the
  quotient is the coset space of the subgroup.
- `GlobalCentre.commute_atIndices` says that a rational central element acts
  on a tuple of local components by a central element. The proof applies
  `Centre.commute_onPoints` in each local component.
- `GlobalCentre.translateTest T hT z` is \(f\mapsto f_z\), \(f_z(x)=f(zx)\), on
  the test space `T.space`, given `hT`, the invariance of `T.space` under the
  translations by \(Z(G)_{V,o}\). It is linear, and `GlobalCentre.translateTest_apply`
  is the formula \(f_z(x)=f(zx)\) on the height domain.

If \(w\) lies in the kernel and acts on the component \(j\) by
\(c\in Z_V\), then \(f_{zw}=\zeta_V(c)^{-1}f_z\) on that component, by the
\(\zeta_V^{-1}\)-equivariance of tests. So the translate depends on the
representative of a class in \(Z(G)^-_{V,o}\) only through these values of
\(\zeta_V\). `GlobalCentre.TrivialOnTorusKernel Q Z V ζ` is the condition
that all of them equal \(1\).

- `GlobalCentre.translateTest_mul_of_mem`: under this condition,
  \(f_{zw}=f_z\) for \(w\) in the kernel. The proof moves the action of
  \(w\), which is \(c\) by hypothesis, past the central action of \(z\) and
  applies the equivariance of tests.
- `GlobalCentre.translateTest_eq_of_mk_eq`: under the same condition, two
  representatives of one class give the same translate, since they differ by
  an element of the kernel.
- `GlobalCentre.classTranslate` is the translate by the chosen representative
  `Quotient.out` of a class. `GlobalCentre.classTranslate_mk` says that under
  the condition it equals the translate by any representative.

`GlobalCentralTorus.Character.TrivialOnBoundedOutside ζ V` says that at every
place \(v\notin V\) the local character \(\zeta_v\) is trivial on every
element of \(Z(F_v)\) that lies in a compact subgroup. This is what
Arthur's assumption \(V\supseteq V_{\rm ram}(G,\zeta)\) gives at those places.

This module does not prove `TrivialOnTorusKernel`. In Arthur's setting it
holds because an element \(w\) of the kernel is a rational point of \(Z\)
(\(Z\) is a closed subgroup of \(Z(G)\)) that is bounded outside \(V\). Then
\(\zeta(w)=1\) and \(\zeta_v(w_v)=1\) for \(v\notin V\supseteq V_{\rm ram}(G,\zeta)\),
so \(\zeta_V(w_V)=1\).
