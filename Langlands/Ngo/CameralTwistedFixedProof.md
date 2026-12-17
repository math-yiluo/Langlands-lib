# The twisted fixed Weil group

`Langlands.Ngo.cameralTwistedFixed` proves `CameralTwistedFixedStatement`.
The group is smooth, affine over the twisted quotient, and commutative.
One evaluation induces the required bijections on every test for every
auxiliary torsor inducing the given outer torsor.

The reference is Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), Lemma 2.4.1 on p. 33 and §2.4.4 on p. 35.
The split fixed group comes from `Cameral.fixedModel`, which uses good
characteristic for the finite free toral quotient and invertibility of the
Weyl group order. The diagonal fixed-point description after twisting is
implemented here by descent of families. This works with the discrete
étale torsors in the statement, without a global finite Galois cover.

## Local comparison

Let $B$ denote the twisted quotient. `FixedSheaf.functor` for the identity
change of group is an fppf sheaf on schemes over $B$. Its coordinates are
the natural equivariant families with the original outer frames. In the
presence of a section of the torsor, `FixedSheaf.framed` represents the
restriction of this sheaf by the pullback of the split fixed group along
the split parameter. This uses the universal cameral lift on affine tests
and cover density to pass to all schemes over the framed test. In particular,
the representative is smooth over the test and is affine when the test is
affine. See `CameralFixedLocal` for the local identification and the proof
that `reframe` is bijective even when a test has no chosen frame.

## Descent of the representative

The argument adapts the affine descent construction in `AffineTwistProof`.
On an affine scheme over $B$, pull back the torsor and choose an étale
trivializing cover. Its disjoint union carries a section by the Zariski
sheaf property. On overlaps of distinct summands the test is empty, so
simple transitivity gives uniqueness of sections there. An affine étale
refinement of this surjection provides a single affine étale surjection
carrying a section (`affine_frame`).

Apply `FppfQuasiAffineRepresentabilityDescent.quasiAffineModel` to descend
the representative along this surjection. The comparison of representatives
identifies the base change of the descended scheme with the given local
one. `FaithfullyFlatAffineDescent.isAffine_of_isPullback` now gives
affineness. Smoothness descends along the same surjective flat quasi-compact
map. This proves `affine_model`. Using the standard affine open cover of
$B$, `LocalRepresentation.exists_representation` glues the representatives.
Both relative affineness and smoothness are local on the target, hence hold
for the resulting map to $B$.

## Group and evaluation

Compose the representing equivalence with `FixedSheaf.equiv` for each
parameter. Its naturality is `FixedSheaf.equiv_map` together with naturality
of the representing bijection. `Cameral.mkTwistedFixed` equips the scheme
with the commutative group law of families and evaluates the family at the
identity map of the test in the given frame. The resulting family recovers
the original bijection. For an auxiliary torsor this evaluation is followed
by `reframe`, which is bijective by `FixedSheaf.reframe_bijective`.
