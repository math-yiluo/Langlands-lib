# Statements on rigid inner twists

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §3.1 (printed p. 570) and
§5.1 (pp. 590–595). Definitions are in `Langlands.Endoscopy.Rigid.InnerTwist`. This file states
the results and does not prove them. Throughout, `F` has characteristic `0` and `K` is a
separable closure.

- `LevelProjSurjectiveStatement` (§3.1, "for every `(E/F, n)` the canonical map
  `u → u_{E/F,n}` is an epimorphism"): `u(K) → u_{E/F,n}(K)` is surjective. The transition maps
  (3.2) are surjective on `K`-points because the power maps `μ_m(K) → μ_n(K)` are, and König's
  lemma for the finite inverse system gives the lift.
- `RigidInnerTwistClassificationStatement` (§5.1, "the set of isomorphism classes of `RI_Z(G)`
  is `H¹(u → W, Z → G)`"): for `G` connected reductive and `Z → G` a finite central
  monomorphism, two rigid inner twists are isomorphic exactly when their cocycles have the same
  class, and every class comes from a rigid inner twist with connected reductive target.
- `RigidInnerTwistAutomorphismStatement` (Fact 5.1): an automorphism `(f, g)` of a rigid inner
  twist `(ψ, z) : G → G'` is the inner automorphism of `G'` by `ψ(g)`, and `ψ(g) ∈ G'(F)`.
- `InvariantWellDefinedStatement` (§5.1): the class of `w ↦ g⁻¹ z(w) w(g)` is independent of the
  choice of `g` and unchanged when `δ̇'` is replaced by an isomorphic object of `𝒞_Z(δ)`; the
  statement covers both, since the choice of `g` is the case of the identity isomorphism.
- `InvariantBijectionStatement` (§5.1, "the usual argument ([Kal11, Lemma 2.1.5]) shows that
  the map `δ̇' ↦ inv(δ, δ̇')` sets up a bijection between the set of isomorphism classes in
  `𝒞_Z(δ)` and `H¹(u → W, Z → S)`"): every class is an invariant, and objects with equal
  invariants are isomorphic by an isomorphism of rigid inner twists carrying one point to the
  other. The source takes `δ` strongly regular, so that `S` is a maximal torus; the statement is
  made for every rational point and its centralizer, the generality in which the argument works.

Kaletha's statement that every object of `𝒞_Z(δ)` for quasi-split `G` is stably conjugate to some
`δ ∈ G_sr(F)` (Kottwitz, 1982, Corollary 2.2) needs strongly regular elements and is not stated
here.
