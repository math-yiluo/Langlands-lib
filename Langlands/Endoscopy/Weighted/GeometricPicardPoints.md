# Geometric points of the unframed Picard group

Let $J$ be a commutative group scheme on $X/k$ and let $P$ be an
`UnframedPicardRepresentation` of its torsors. For any algebraically closed
field $\Omega$ with structure morphism $s:\operatorname{Spec}\Omega\to
\operatorname{Spec} k$, `GeometricPicard.pointEquiv` gives the bijection
$$
\{J\text{-torsors on }X_\Omega\}/\simeq\ \longrightarrow\ P(\Omega).
$$
Here the source is evaluated using the stack of bundles and the target uses
the specified structure morphism. This result assumes the representation.

To prove `id_mem`, refine a covering sieve on the geometric test in the
relative fppf site to a jointly surjective family of flat morphisms locally
of finite presentation. Choose a member whose image contains the unique
point. It is locally of finite type, so the geometric point lifting lemma
`SpaceFamily.exists_lift_of_mem_range` lifts the identity to this member.
The section is automatically over the base. Closure of the sieve under
precomposition puts the identity in the sieve.

The equalizer sieve for two classes with the same image and the image
sieve of any point are covering by the local injectivity and local
surjectivity in the representation. Evaluating both at the identity gives
`classify_bijective`. Taking a quotient representative and using the
counit of the bundle stack equivalence gives `point_surjective`. Equality
of two points gives an isomorphism in the stack by quotient exactness.
Fullness lifts its morphism to the bundle groupoid, proving `point_eq_iff`
together with invariance under bundle morphisms.

Over a finite field, use the algebraic closure as test scheme. The
restriction formula for the classifying morphism along the spectrum of
the inverse cardinality power automorphism is `point_frobenius`. Thus
pullback of bundles induces geometric Frobenius on the represented points,
with the convention used in the Lang map.
