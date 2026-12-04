# Conjugating a test

For two `F`-bases `b`, `b'` of `E`, restriction of scalars along `b` is restriction along
`b'` followed by conjugation by the change-of-basis matrix
(`restrictionEmbedding_eq_basisChange`). The auxiliary test on `GL_{md}(F)` of
Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1 (printed pp. 185–186), is
built for an integral basis. It is transported to an arbitrary basis by composing with a
conjugation. This module provides the facts about conjugates of tests used for that
transport.

## Statements

* `IsSupercuspidalCoefficient.conj`: let `K` be a nonarchimedean local field. If `f` is a
  matrix coefficient, with a smooth functional, of an irreducible smooth supercuspidal
  representation of `GL_N(K)`, then so is `g ↦ f(Q⁻¹ g Q)` for every `Q ∈ GL_N(K)`.
* `conj_mem_span`: conjugation preserves the complex span of such coefficients.
* `isCompact_quotientSupport_of_subset`: let `z : A → G` be a homomorphism of groups
  with central image, with `G` topological. Let `f : G → ℂ` be locally constant with
  `f(z(a) g) = χ(a) f(g)` and `χ(a) ≠ 0` for all `a`. If the image of the support of `f`
  in `G ⧸ z(A)` lies in a compact set, then this image
  (`Hecke.CentralCharacterTest.quotientSupport`) is compact.

## Proof

* `IsSupercuspidalCoefficient.conj`: if `f(g) = ℓ(ρ(g) w)`, then
  `f(Q⁻¹ g Q) = ℓ'(ρ(g) w')` with `w' = ρ(Q) w` and `ℓ' = ℓ ∘ ρ(Q⁻¹)`. This `ℓ'` is the
  image of `ℓ` under the contragredient action of `Q`. It is a smooth vector of the dual,
  since smooth vectors are stable under the group action (`isSmoothVector_apply`). The
  representation is unchanged.
* `conj_mem_span`: precomposition with `g ↦ Q⁻¹ g Q` is linear and maps the generators
  into the span.
* `isCompact_quotientSupport_of_subset`: the support of `f` is clopen, since `f` is locally
  constant. It is saturated for the quotient map, because the factors `χ(a)` are nonzero
  and `z(A)` is central. Hence the projected support is closed: it is the image of a
  saturated closed set under a quotient map. A closed subset of a compact set is compact.
