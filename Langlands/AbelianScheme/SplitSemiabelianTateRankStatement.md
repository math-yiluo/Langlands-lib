# The Tate rank of a semiabelian variety

`Langlands.AbelianScheme.SplitSemiabelianTateRankStatement` says that over an algebraically
closed field `k`, for a prime `ℓ` different from the characteristic of `k`, the rational
`ℓ`-adic Tate module of an extension `G` of an abelian variety by a split torus of rank `μ`
is finite-dimensional of dimension `2 n - μ`, where `n` is the dimension of `G`. This is the
case of zero unipotent rank of the rank relations (2.1.10) and (2.1.11) of SGA 7 I,
Exposé IX. The module states the proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- an algebraically closed field `k` and a natural number `ℓ` with `Fact ℓ.Prime` and
  `(ℓ : k) ≠ 0`;
- a commutative group scheme `G : CommGroupScheme (Spec k)` and a natural number `n` with
  `SmoothOfRelativeDimension n G.X.hom`, so that `G` is smooth of dimension `n` over `k`;
- a presentation `P : SplitSemiabelianPresentation G`, the structure of
  `Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`: an abelian scheme
  `P.quotient` over `Spec k`, a homomorphism `P.quotientMap : G ⟶ P.quotient` whose
  underlying morphism is smooth and surjective, a natural number `P.torusRank` and an
  isomorphism `P.torusIso` from the split torus `𝔾_m^{P.torusRank}` over `k` to the
  scheme-theoretic kernel of `P.quotientMap`.

Write `V_ℓ(G)` for `GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 _)) ℓ`, the
rational `ℓ`-adic Tate module `ℚ_ℓ ⊗ lim_m G(k)[ℓ^m]` of the group of `k`-points of `G`, from
`Langlands/AbelianScheme/Tate/PrimeAdic.lean`. The conclusion is that `V_ℓ(G)` is
finite-dimensional over `ℚ_ℓ` and

`Module.finrank ℚ_ℓ V_ℓ(G) + P.torusRank = 2 * n`.

## Relation to the source

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX (Lecture Notes in
Mathematics 288, 1972), in the registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, section 2, 2.1. For the
identity component `A_o^o` of the special fibre of a Néron model, with largest subtorus
`T_o`, unipotent part `U_o` and abelian quotient `B_o`, and `ℓ` different from the
characteristic of `k`:

- (2.1.8): when `A_o^o / T_o` is the abelian variety `B_o` (zero unipotent rank, 2.1.5),
  there is an exact sequence `0 → T_ℓ(T_o) → T_ℓ(A_o^o) → T_ℓ(B_o) → 0`;
- (2.1.9)–(2.1.10): with `n = dim A_o`, `μ = dim T_o`, `λ = dim U_o` and `α = dim B_o`, one
  has `n = μ + λ + α`;
- (2.1.11): `rank T_ℓ(T_o) = μ`, `rank T_ℓ(B_o) = 2α` (a theorem of Weil) and
  `rank T_ℓ(A_o^o) = μ + 2α`.

With `λ = 0` these give `rank T_ℓ(A_o^o) = μ + 2α = 2n - μ`. The argument uses only that
`A_o^o` is an extension of an abelian variety by a torus, and the Lean statement is this
rank relation for any such extension `G` over an algebraically closed field:

- Since `P.quotientMap` is smooth and surjective with kernel the torus `T = 𝔾_m^μ`
  (`μ = P.torusRank`), its fibres are torsors under `T`, so `B = P.quotient` has
  dimension `α = n - μ`, and `G` is an extension of `B` by `T` as fppf sheaves.
- Multiplication by `ℓ^m` is surjective on `T(k) = (k^×)^μ` because `k` is algebraically
  closed, so the snake lemma gives exact sequences
  `0 → T(k)[ℓ^m] → G(k)[ℓ^m] → B(k)[ℓ^m] → 0` of finite groups, and in the limit the
  sequence (2.1.8) `0 → T_ℓ(T) → T_ℓ(G) → T_ℓ(B) → 0` of `ℤ_ℓ`-modules.
- `T_ℓ(T) ≅ ℤ_ℓ^μ` and, by Weil's theorem, `T_ℓ(B)` is free of rank `2α`. Hence `V_ℓ(G)` is
  finite-dimensional of dimension `μ + 2α = 2n - μ`.

In the source the Tate modules are pro-group schemes over `k`; over the algebraically closed
field `k` their `k`-points are the Tate modules of the groups of `k`-points used here.
