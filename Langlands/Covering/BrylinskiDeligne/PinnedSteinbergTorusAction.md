# The pinned torus action on the Steinberg group

Let \(p\) be a split pinning of an affine group over a field \(k\). Use
the signed root coordinates of a Chevalley model of \(p\). For a point
\(t\in T(k)\) of the pinned torus, the automorphism of the Steinberg group
sends \(x_\alpha(s)\) to \(x_\alpha(\alpha(t)s)\). It induces the same
rule on the quotient that imposes multiplicativity of the torus words.
The projections to the actual rational points intertwine these actions
with conjugation by the image of \(t\) in \(G(k)\).

`chevalleySteinbergData_commutatorTerm_root` gives the root \(i\alpha+j\beta\)
of a term of bidegree \((i,j)\) in either branch. Rescaling its coefficient
preserves its root and exponents, so the proof uses the root equality of
the corresponding integral `CommutatorTerm`.
`chevalleySteinbergData_isRootLabelling` combines this identity with the
fact that reflection in \(\alpha\) sends \(\alpha\) to \(-\alpha\).
The compatibility condition for commutator terms is used in the branch
with commutator relations. Evaluation of characters at \(t\) converts
negation into inversion and \(i\alpha+j\beta\) into
\(\alpha(t)^i\beta(t)^j\). Multiplicativity of each root character on
\(T(k)\) gives `pinnedTorusRootCharacters`, the homomorphism to
`SteinbergPresentationData.rootCharacters`.

The action homomorphisms `pinnedSteinbergTorusAction` and
`pinnedTorusDefectTorusAction` compose that homomorphism with the existing
character actions. The transported root parametrization of \(\alpha\) is
torus-equivariant on all test schemes. Applying this identity on
\(\operatorname{Spec} k\) gives the rational scalar \(\alpha(t)\), which
commutes with the integral sign of the chosen coordinate in \(k\). This
gives `pinnedSteinbergRoot_conj`. The two homomorphisms in each equivariance
identity agree on the root generators, so they agree on the entire
presented group. These are `pinnedSteinbergProjection_torusAction` and
`pinnedTorusDefectProjection_torusAction`. When the Steinberg projection is
a universal central extension, `pinnedSteinbergTorusAction_eq_liftAut`
applies uniqueness of the lift to that equivariance identity.

## Source

Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, Chapter 3,
Lemma 15 and Lemma 20(c), printed pp. 19 and 23 (PDF pp. 32 and 36), and
Chapter 7, property (ix), printed p. 49 (PDF p. 62). Registered source
`steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
Lemma 15 supplies the root and exponent of each ordered term. Lemma 20(c)
gives torus conjugation for the coroot points with scalar
\(\beta(\alpha^\vee(a))=a^{\langle\beta,\alpha^\vee\rangle}\).
The construction here evaluates \(\beta\) at each point of the actual
pinned torus, using the torus-equivariance of its root parametrizations.
Property (ix) supplies the uniqueness used for a universal central
extension. The identities and equivariance hold over every field in both
rank branches of the presentation.
