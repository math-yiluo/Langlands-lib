# The Casimir operator on the smooth functions of an irreducible summand

Module `Langlands.Shimura.Unitary.HarrisUnitarySmoothCasimir` proves that the Casimir
operator acts by a scalar on the smooth functions whose square-integrable class lies in a
topologically irreducible closed invariant subspace of `L²(Δ \ G¹)`.

## Setting

`G¹ = HarrisUnitaryGroup n I d` is the norm-one group with `0 < n`, `Δ` a subgroup with compact
left quotient `Q = Δ \ G¹`, `S∞ = harrisUnitarySmoothQuotient n I d Δ` the smooth functions
on `Q`, `R = harrisUnitarySmoothRightAction n I d Δ` right translation on them, and
`π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ S∞` a Lie action differentiating right
translation (`IsHarrisUnitarySmoothQuotientDifferential n I d Δ π`). `L` is a
square-integrable realization (`HarrisUnitaryQuotientL2`) with embedding
`L.smoothEmbedding : S∞ → Lp ℂ 2 L.measure`. The Casimir operator `harrisUnitaryCasimir π`,
the matrix units `E^i_{ab}` and the involution `σ = harrisUnitaryLieInvolution d` are those of
`HarrisUnitaryCasimir`.

## Declarations

- `FormalAdjointCommutant.exists_eq_smul_of_embedding` (namespace
  `Langlands.Archimedean.FormalAdjointCommutant`): **Schur's lemma along an embedding.** Let
  `ρ : G →* (E →L[ℂ] E)` be a topologically irreducible representation on a complex Hilbert
  space preserving inner products, `σ g` linear operators on a complex vector space `V`, and
  `j : V → E` an injective linear map with `j (σ g v) = ρ g (j v)`. A linear operator `D` on
  `V` that has a formal adjoint `D'` (`⟪j (D v), j w⟫ = ⟪j v, j (D' w)⟫`) and commutes with
  every `σ g` is a scalar: `D v = c • v` for some `c` and all `v`. If `j = 0` then `V = 0` and
  any `c` works. Otherwise the Library's `exists_eq_smul_of_formalAdjoint_commute` applies to
  the nonzero invariant subspace `range j` and the operators transported along the linear
  isomorphism `V ≃ range j`, and injectivity of `j` brings the scalar back to `V`.
- `inner_smoothEmbedding_lie`: for every `X` in the complex Lie algebra and `f, h ∈ S∞`,
  `⟪L.smoothEmbedding (π X f), L.smoothEmbedding h⟫ =
  ⟪L.smoothEmbedding f, L.smoothEmbedding (π (σ X) h)⟫`. For `X` in the real form,
  `σ X = -X` (`mem_harrisUnitaryRealForm_iff`) and the identity is the skew-symmetry
  `inner_smoothEmbedding_lie_add` of `HarrisUnitarySmoothDifferential`. Both sides are
  additive in `X`, and conjugate-linear in the same way, because `σ (c X) = conj(c) σ X`; the
  real form spans the Lie algebra over `ℂ` (`harrisUnitaryRealForm_induction`).
- `inner_smoothEmbedding_casimir`: hence `harrisUnitaryCasimir π` has the formal adjoint
  `∑_i ∑_{a,b} π(σ E^i_{ba}) π(σ E^i_{ab})`.
- `exists_harrisUnitaryCasimir_eq_smul` (**main theorem**): assume `Q` compact, `H` a
  nonzero closed subspace of `Lp ℂ 2 L.measure` with `L.rightAction g H ⊆ H` for all `g`,
  whose only closed invariant subspaces are `0` and `H`. Then there is `c : ℂ` with
  `harrisUnitaryCasimir π f = c • f` for every `f ∈ S∞` with `L.smoothEmbedding f ∈ H`.

## Proof of the main theorem

Restrict `L.rightAction` to `H` (`invariantSubmoduleRepresentation`). It preserves inner
products, and it is topologically irreducible: a closed invariant subspace of `H` maps to a
closed invariant subspace of `L²` contained in `H`, which is `0` or `H` by hypothesis. Let
`V = {f ∈ S∞ | L.smoothEmbedding f ∈ H}`. Right translation preserves `V`
(`L.smoothEmbedding_equivariant`), and so do the Casimir operator and its formal adjoint,
because each `π X` preserves the smooth functions with class in a closed invariant subspace
(`smoothEmbedding_lie_mem`). The map `j : V → H` induced by `L.smoothEmbedding` is injective
and equivariant. The Casimir operator commutes with right translation by
`harrisUnitaryCasimir_comm`, whose hypothesis `R(g) π(X) = π(Ad(g) X) R(g)` is the covariance
`smoothRightAction_lie`. Schur's lemma along the embedding gives the scalar.

## Source

N. Wallach, *Real reductive groups I*, Pure and Applied Mathematics 132, Academic Press, 1988,
Lemma 1.6.5, printed p. 34: for an irreducible unitary representation `(π, H)` of `G`, every
element of `Z_G(𝔤_ℂ)` (the `Ad(G)`-invariant elements of the enveloping algebra) acts by a
scalar on the smooth vectors `H^∞`. Wallach applies his Proposition 1.2.2 to `T = π(z)` and
`S = π(z^*)`, where `z ↦ z^*` is the conjugate-linear anti-automorphism with
`X^* = -conj(X)` on `𝔤_ℂ`. The Lean theorem is that argument on the subspace of smooth
functions whose class lies in `H` rather than on all smooth vectors of `H`. The formal adjoint
`π(σ X)` of `π(X)` is the operator form of `X^* = -conj(X)`: on the real form `σ X = -X`, and
`σ` is conjugate-linear.
