# Reductive neutral components of fixed groups of finite actions

This module states, and does not prove, `FiniteFixedReductiveStatement`
(namespace `Langlands.Geometry.Building`).

## Statement

Let `k` be a field, `H` a connected reductive group over `k`
(`IsConnectedReductive H`), and `Θ` a finite group whose order `Nat.card Θ`
is nonzero in `k`. Let `θ : Θ →* Aut H` be an action of `Θ` on `H` by
automorphisms of group schemes over `k`. Let `c : C ⟶ H` be a closed subgroup
(`IsClosedSubgroup c`) representing the fixed points of `θ`, in the sense of
`IsFixedPointRepresentation θ c` from the module `WeilRestriction`: `c` is a
monomorphism, and a point `h : T ⟶ H` of any test scheme `T` over `k` factors
through `c` exactly when `θ t` fixes `h` for every `t : Θ`.

Then `C` is smooth over `k`, and its identity component
`identityComponent C`, the group `(H^Θ)⁰`, is connected reductive.

The `letI` bindings in the Lean statement only supply the instances that
`identityComponent C` requires: smoothness of `C` from the first conclusion,
affineness of `H` from `IsConnectedReductive H`, and affineness of `C`
because `c` is a closed immersion into the affine group `H`.

## Remarks on the formulation

- Smoothness of `C` is the result `finiteFixedSubgroupSmooth` of the module
  `FiniteFixedSmooth`, applied to `H` over the Noetherian ring `k` and
  transported to `C`, since two representatives of the fixed-point functor
  are isomorphic. It is part of the conclusion so that the identity component
  can be formed.
- The fixed points are represented by a closed subgroup for every action of a
  finite group on a separated group scheme, in particular on `H`:
  `exists_isFixedPointRepresentation` in `FiniteFixedSmooth` gives one, and
  `IsFixedPointRepresentation.isClosedSubgroup` shows that every
  representative is closed. The statement quantifies over every closed
  representative.
- The order of `Θ` is required to be invertible in `k`, that is, not divisible
  by the characteristic of `k`.
- The action is a homomorphism `θ`, not necessarily injective. Its image
  `θ(Θ)` is a finite subgroup of the automorphisms of `H` whose order divides
  that of `Θ`, and it has the same fixed points as `Θ`; so the statement is the
  cited theorem applied to `θ(Θ)`.

## Source

G. Prasad and J.-K. Yu, *On finite group actions on reductive groups and
buildings*, Invent. Math. 147 (2002), 545–560, §2, Theorem 2.1 (p. 557). There
`k` is an arbitrary field, `H` a connected reductive `k`-group, `F` a finite
subgroup of `Aut_k(H)` and `G` the identity component of the subgroup `H^F` of
points fixed by `F`; the theorem reads: "Assume that `#F` is not divisible by
the characteristic of `k`. Then `G = (H^F)°` is a reductive group." Its proofs
(§§2.2–2.4) work over an algebraically closed field; the characteristic-free
proof (§2.4) shows that the orbit of the canonical homomorphism `F → H ⋊ F`
under conjugation is closed, so its stabilizer, an extension of a finite group
by `H^F`, is reductive. Remark 2.5 there shows that the hypothesis on `#F`
cannot be dropped: for `H = SL₂` and `F` a group of order `p` of upper
triangular unipotent matrices, `(H^F)°` is the unipotent upper triangular
subgroup.

The same theorem is attributed to R. W. Richardson, *On orbits of algebraic
groups and Lie groups*, Bull. Austral. Math. Soc. 25 (1982), no. 1, 1–28,
Proposition 10.1.5, in the following places, which quote both references with
the hypothesis that the order of `Θ` is not divisible by the residue
characteristic:

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), source
  `kaletha-prasad-2023-bruhat-tits-new-approach`, introduction to Chapter 12
  (printed p. 436, PDF p. 467) and §12.2.2 (printed p. 439, PDF p. 470):
  for a connected reductive group `H` over the fraction field `K` of a
  discretely valued Henselian local ring with algebraically closed residue
  field and a finite group `Θ` of `K`-automorphisms of `H` of order not
  divisible by the residue characteristic, "`G := (H^Θ)⁰` is a reductive
  group, see [Ric82, Proposition 10.1.5] or [PY02, Theorem 2.1]".
- G. Prasad, *Finite group actions on reductive groups and buildings and
  tamely-ramified descent in Bruhat–Tits theory*, arXiv:1705.02906v5, source
  `prasad-2017-finite-group-actions-arxiv`, introduction, p. 2, with the same
  sentence and citations, for a residue field that is separably closed.

The residue characteristic is `0` or the characteristic of the residue field,
and the characteristic of `K` is `0` or equal to it, so in those settings the
order of `Θ` is invertible in `K` and they are special cases of the statement
here.

The proofs in Prasad–Yu work over an algebraically closed field. The Library's
`IsConnectedReductive` is likewise a geometric condition: smooth, affine and
connected, with trivial unipotent radical after base change to an algebraic
closure of `k`.
