# Holomorphy of normalized intertwining operators for Speh blocks

## Statement

`SpehBlockHolomorphyStatement` says the following. Let `J_1, …, J_m` be representations of
the blocks of `B`, each isomorphic to a Speh representation: for every `k` there are a Speh
datum `d : Classification.SpehDatum` (a representation `δ` of `GL_r(F)` and a length `ℓ`,
with `d.degree = ℓ r = B.size k`) and a representation `S` of `GL_{ℓ r}(F)` with
`d.IsSpeh S` and `S ≅ J_k` after transport along `d.degree = B.size k`. Let `t ∈ ℂ^m` with
`Re(t_k - t_l) > -1` for all `k < l`. Then for every `σ ∈ S_m` the normalized operator
`N(σ, J, ·)` is holomorphic at `t` (`IsNormalizedHolomorphicAt`) and every value of it at
`t` (`IsNormalizedValue`) is nonzero.

`d.IsSpeh S` says that `δ` is irreducible, unitarizable and square-integrable and that `S` is
the irreducible quotient, unique up to isomorphism, of the normalized product
`ν^((ℓ-1)/2) δ × ν^((ℓ-3)/2) δ × ⋯ × ν^(-(ℓ-1)/2) δ`, `ν = |det|`. With `b = (ℓ - 1)/2` this
is MW's Speh representation `J(δ, -b, b)`, the irreducible quotient of
`δ[b] × ⋯ × δ[-b]` (§I.5, printed p. 612). In particular each `J_k` is irreducible.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`. The operators `N(σ, J, t)`, their presentations, holomorphy and values
are those of the modules `Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.10, Proposition and its proof, printed pp. 639–640. MW write an irreducible
  unitary representation as `J(δ_1, -b_1, b_1)[v_1] × ⋯ × J(δ_k, -b_k, b_k)[v_k]` with
  `-1/2 < v_i < 1/2` and put `e(π) = 2 inf_i (1/2 - |v_i|)`; the Proposition says that
  `N(σ, π, ·)` is holomorphic at `s` and `N(σ, π, s) ≠ 0` when `Re(s_i - s_j) > -inf_h e(π_h)`
  for all `i < j`. A Speh representation `J(δ, -b, b)` is irreducible and unitary (§I.5 (1))
  with the single exponent `v = 0`, so `e(J) = 1`, and the Proposition for blocks that are
  Speh representations is this statement.
- In MW's proof the Speh pieces `J(δ_k, a_k, b_k)` are placed in the situation of Lemma I.8
  (§I.8, printed pp. 633–634): the operator `N(σ', J, ·)` is the operator of Lemma I.8 (i),
  and Lemma I.8 (ii) gives its holomorphy and nonvanishing once condition (P) of §I.8 is
  checked; MW check (P) from condition (a) of the Proposition, which for Speh blocks reads
  `Re(s_i - s_j) > -1` (p. 639, last paragraph, to p. 640).

## Remarks

- The Library's `UnitaryHolomorphyStatement` (MW Proposition I.10) assumes blocks that are
  products of Speh representations and complementary inductions, together with
  unitarizability of the blocks; this statement treats blocks that are Speh representations,
  with the bound `ε = 1`, and does not assume unitarizability.
- MW's §I.11 Proposition, stated in the Library as `GenericSegmentDiagramStatement`,
  generalizes Lemma I.8 from square-integrable to generic unitary representations.
- This module states the property and does not prove it.
