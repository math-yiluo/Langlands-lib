# Semicontinuity of the abelian and affine ranks

The module `Langlands.AbelianScheme.ChevalleyRankSemicontinuity` states
Ngô's Lemma 5.6.3: in a smooth commutative group scheme the dimension of the
abelian part of the geometric fibres is lower semicontinuous and the dimension
of the affine part is upper semicontinuous. The file states the lemma and does
not prove it.

## Ranks of a geometric fibre

`HasChevalleyRanks G a t` concerns a commutative group scheme `G` over
`Spec Ω`, with `Ω` an algebraically closed field. It holds when there are

- a commutative group scheme `J` and a homomorphism `i : J ⟶ G` such that
  `GroupScheme.IsRelativeIdentityComponent G.toGrp (CommGroupScheme.groupHom i)`,
  so that `i` is an open immersion onto the identity component of `G`;
- an abelian scheme `B` over `Spec Ω` of relative dimension `a` and a
  homomorphism `q : J ⟶ B` whose underlying morphism of schemes is surjective;
- such that the kernel `CommGroupScheme.kernel q` is smooth of relative
  dimension `t`, affine over `Spec Ω`, and connected.

This is the decomposition of Chevalley's theorem in the form of
`Langlands.AbelianScheme.CommutativeChevalleyStatement`: the identity component
is an extension of an abelian variety of dimension `a` by a connected smooth
affine group of dimension `t`. In Ngô's notation `a` is `τ_s`, the dimension
of the abelian part, and `t` is `δ_s`, the dimension of the affine part.

`chevalleyRankLocus P p` is the set of points `x` of the base `S` for which
some geometric point `s : Spec Ω ⟶ S` with image `x` has a fibre
`(CommGroupScheme.baseChange s).obj P` with ranks `(a, t)` satisfying the
predicate `p a t`.

## The statement

`ChevalleyRankSemicontinuityStatement` asserts, for every scheme `S` and every
commutative group scheme `P` over `S` whose structure morphism is smooth, the
conjunction of four facts.

1. Every geometric fibre has ranks: for every algebraically closed field `Ω`
   in the universe of `S` and every `s : Spec Ω ⟶ S` there are `a` and `t`
   with `HasChevalleyRanks` of the fibre over `s`.
2. The ranks depend only on the image point: two geometric points with the
   same image in `S` (in particular one geometric point twice) give the same
   pair `(a, t)`.
3. For every `n`, the locus where the abelian rank is at least `n` is open in
   `S`.
4. For every `n`, the locus where the affine rank is at most `n` is open in
   `S`.

Parts 3 and 4 are lower semicontinuity of `s ↦ τ_s` and upper semicontinuity
of `s ↦ δ_s` on the underlying topological space of `S`; by part 2 the
functions are well defined there.

## Relation to the source

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), Lemma 5.6.3, printed pp. 100–101, asks `P` to be smooth, commutative and
of finite type. The statement here asks only smoothness of the structure
morphism, hence local finite presentation, without quasi-compactness. The
ranks are defined through the identity components of the geometric fibres,
which are of finite type, so the statement is meaningful in this generality;
it covers the group schemes locally of finite type to which Ngô applies the
lemma in 5.6.2, the torsors under `J_a` trivialized at a point.

Ngô's proof reduces to connected fibres over a strictly henselian base and
compares the lengths of the étale quasi-finite group scheme `P[ℓ]` at the
closed and generic geometric points, for primes `ℓ` invertible on `S`. The
length of `P_s[ℓ]` is `ℓ^(μ_s + 2τ_s)`, where `μ_s` is the dimension of the
multiplicative part, so this comparison gives
`μ_{s₀} + 2τ_{s₀} ≤ μ_{s₁} + 2τ_{s₁}`; the inequality `τ_{s₀} ≤ τ_{s₁}` for the
abelian rank alone, which part 3 asserts, needs a further argument. Ngô calls
the statement a well-known fact about smooth commutative group schemes.
Upper semicontinuity of the affine rank follows from that of the abelian rank
because `τ_s + δ_s` is the dimension of the fibre, which is locally constant
for a smooth group scheme.
