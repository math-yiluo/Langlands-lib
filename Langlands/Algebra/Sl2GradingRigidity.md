# Rigidity of integer gradings adapted to an `sl₂`-triple

Module `Langlands.Algebra.Sl2GradingRigidity`.

## Definition

Let `K` be a field, `V` a vector space over `K`, `h, e, f` endomorphisms of `V` and `M` a
natural number. `Langlands.Algebra.IsSl2Grading A h e f M` says that the family of subspaces
`A : ℤ → Submodule K V` is an internal integer grading of `V` adapted to `h, e, f` and supported
in `[-M, M]`:

- `total`, `independent`: the subspaces `A n` span `V` and are independent, so `V = ⨁ₙ A n`;
- `bounded`: `A n = 0` whenever `|n| > M`;
- `cartan`: `h` acts on `A n` by the scalar `n` (the image of the integer `n` in `K`);
- `raise`, `lower`: `e` maps `A n` into `A (n + 2)` and `f` maps `A n` into `A (n - 2)`.

No finiteness of `V` is assumed. The degrees are integers, not elements of `K`, and odd
degrees are allowed.

## Statement

`Langlands.Algebra.Sl2GradingRigidityStatement` asserts the following. Let `e f - f e = h` and
suppose that the integers `1, …, M` are nonzero in `K`, that is, `K` has characteristic `0` or
a characteristic `p > M`. Then any two gradings `A` and `B` of `V` with
`IsSl2Grading A h e f M` and `IsSl2Grading B h e f M` are equal.

In characteristic `0`, `A n` is the `n`-eigenspace of `h`, so the grading is determined by `h`
alone. In characteristic `p`, the action of `h` sees a degree only modulo `p`: when
`M < p ≤ 2M`, two degrees in `[-M, M]` can have the same image in `K`. The statement says that
`e` and `f` still determine the grading. A vector of degree `n` is then separated from
vectors of degree `n ± p` because a power of `e` or of `f` kills it.

Neither hypothesis can be dropped.

- The bound on the characteristic is needed. Take `K = 𝔽_p`, `V = K`, `h = e = f = 0` and
  `M = p`. The grading with `V` in degree `0` and the grading with `V` in degree `p` are both
  adapted, and they differ.
- The relation `e f - f e = h` is needed. Take `K = 𝔽_3`, `V = K`, `h = 1`, `e = f = 0` and
  `M = 2`. The grading with `V` in degree `1` and the grading with `V` in degree `-2` are both
  adapted, since `1 = -2` in `𝔽_3`.

## Origin and use

The statement is derived, not quoted. It is a consequence of the `sl₂` computation of
Humphreys, *Introduction to Lie Algebras and Representation Theory* (GTM 9, 1972), §7.2,
Lemma (c), printed p. 32. For a vector `v` of degree `n` killed by `e`, that computation gives
`e f^{j+1} v = (j + 1)(n − j) f^j v` with no division, so it holds in every characteristic.
When the integers `1, …, M` are nonzero this identity rules out a nonzero vector of negative
degree killed by `e`, and rigidity follows.

The statement is motivated by cocharacters attached to `sl₂`-triples in a Lie algebra in
characteristic `p`, as in the integration of a graded triple in
`Langlands.Endoscopy.Weighted.GradedSl2Integration`. Let `λ` be a cocharacter with
`dλ(1) = H` under which `X` has weight `2` and `Y` weight `-2`, where `(H, X, Y)` is an
`sl₂`-triple, and suppose all weights of the adjoint representation lie in `[-M, M]`. Then the
`λ`-weight decomposition of the Lie algebra is adapted to `ad H, ad X, ad Y`, and
`ad X ∘ ad Y − ad Y ∘ ad X = ad H`. Under the characteristic bound, any two such cocharacters
therefore have the same weight spaces. This file states only the linear-algebra result and
does not apply it to cocharacters.
