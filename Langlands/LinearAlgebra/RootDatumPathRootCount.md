# Roots supported on a path of simple roots

Module: `Langlands.LinearAlgebra.RootDatumPathRootCount`
(namespace `Langlands.LinearAlgebra.PathRootCount`). It imports only Mathlib.

The module proves a lower bound for the number of roots of a root pairing over `ℤ` whose
Dynkin diagram contains a path of four simple roots:

```lean
theorem two_mul_card_support_add_six_le [Finite ι]
    (hneg : ∀ i ∈ b.support, ∀ j ∈ b.support, i ≠ j → P.pairing i j ≤ 0)
    (v : Fin 4 → ι) (hv : Function.Injective v) (hmem : ∀ k, v k ∈ b.support)
    (hadj : ∀ k : Fin 3, P.pairing (v k.succ) (v k.castSucc) ≠ 0) :
    2 * (b.support.card + 6) ≤ Nat.card ι
```

Here `P : RootPairing ι ℤ X Y` is a root pairing between abelian groups `X` and `Y` with
roots indexed by the finite type `ι`, and `b : P.Base` is a base, whose support
`b.support` is the set of indices of the simple roots. The hypotheses are:

* `hneg`: two distinct simple roots pair nonpositively, `⟨α_i, α_j^∨⟩ ≤ 0`;
* `v` lists four distinct simple roots `α_{v 0}, α_{v 1}, α_{v 2}, α_{v 3}`;
* `hadj`: consecutive members of the list are linked,
  `⟨α_{v (k+1)}, α_{v k}^∨⟩ ≠ 0` for `k = 0, 1, 2`.

Nothing is assumed about the pairings of non-consecutive members of the list. The
conclusion is that `P` has at least `2 (r + 6)` roots, where `r` is the number of simple
roots.

## Declarations

* `HasPositiveRootOn P b S`, for a finite set `S` of root indices: there are a root
  `α_r` and integers `c i` with `α_r = ∑_{i ∈ b.support} c i • α_i`, with `c i > 0` for
  every `i ∈ S`, and with `c i = 0` for every simple index `i` outside `S`. For
  `S ⊆ b.support` this says that some root is a combination of the simple roots whose
  coefficients are positive exactly on `S`.
* `hasPositiveRootOn_singleton`: a simple root `α_i` is such a root for `S = {i}`.
* `HasPositiveRootOn.insert`: the reflection step. Let `S ⊆ b.support`, let `α_r` be a
  root as above for `S`, let `i ∈ S`, and let `j` be a simple index outside `S` with
  `⟨α_i, α_j^∨⟩ ≠ 0`. Then `S ∪ {j}` also carries such a root, under the sign hypothesis
  `hneg`.
* `two_mul_card_le_card`: if every member of a finite family `𝒜` of nonempty subsets of
  `b.support` carries such a root, then `2 |𝒜| ≤ |ι|`.
* `two_mul_card_support_add_six_le`: the bound displayed above.

## Mathematical origin

The module is an auxiliary result of the formalization. It is a special case of the
standard fact about root systems that every connected set of vertices of the Dynkin diagram
is the support of a positive root, obtained by applying simple reflections successively
to a simple root. The module proves the six cases it needs directly from Mathlib's
`RootPairing` and `RootPairing.Base`, using only the nonpositivity of the pairings of
distinct simple roots; it does not use a classification, the irreducibility of the root
system, or the height function. The count `r + 6` is that of the connected subsets used:
the `r` single simple roots and the six sets of consecutive members of the path with at
least two elements.

## Proof

1. *The reflection step* (`HasPositiveRootOn.insert`). Write
   `α_r = ∑_l c l • α_l`. Pairing with `α_j^∨` gives
   `⟨α_r, α_j^∨⟩ = ∑_l c l ⟨α_l, α_j^∨⟩`. The term for `l = j` vanishes because
   `c j = 0`; the terms for `l ∉ S` vanish because `c l = 0`; the terms for `l ∈ S` are
   nonpositive because `c l > 0` and `⟨α_l, α_j^∨⟩ ≤ 0` (`l ≠ j`); and the term for
   `l = i` is negative. Hence `m := ⟨α_r, α_j^∨⟩ < 0`. The reflection of `α_r` in `α_j`
   is the root `α_r - m α_j`, whose coefficients are those of `α_r` except that the
   coefficient at `j` is `-m > 0`.

2. *Counting* (`two_mul_card_le_card`). Choose for each `S ∈ 𝒜` a root `α_{r(S)}` with
   coefficients `c_S`. The map `(S, ±) ↦ ± α_{r(S)}` from `𝒜 × Bool` to the roots is
   injective. Indeed, the simple roots are linearly independent
   (`RootPairing.Base.linearIndepOn_root`), so equal roots have equal coefficients. The
   coefficients of `α_{r(S)}` are nonnegative and positive on the nonempty set `S`, and
   those of `-α_{r(S)}` are nonpositive and negative on `S`, so the sign is determined;
   and `S` is recovered as the set of simple indices with a nonzero coefficient.

3. *The path* (`two_mul_card_support_add_six_le`). Writing `k` for `v k`, the reflection
   step gives roots supported on `{2, 3}`, `{1, 2}`, `{0, 1}` from the simple roots at
   `3`, `2`, `1`, then on `{1, 2, 3}` and `{0, 1, 2}`, and then on `{0, 1, 2, 3}`; each
   step adds the vertex preceding the least vertex of the set, to which it is linked by
   `hadj`. These six sets have at least two elements, so they differ from the `r`
   singletons, and they are pairwise distinct because `v` is injective. Step 2 applied to
   the family of the `r` singletons and these six sets gives `2 (r + 6) ≤ |ι|`.
