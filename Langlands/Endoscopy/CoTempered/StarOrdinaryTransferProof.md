# Proof of the ordinary Jacquet transfer from matching tensor tests

`starOrdinaryTransfer` proves `StarOrdinaryTransferStatement`, a derived criterion for the ordinary transfer in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix C. The theorem has the hypotheses and the universe parameters of the statement. It uses the hypothesis `StarTransferTestsStatement` once. It uses each of the two ECR2 identities only for single matching tensors, never for a sum of tensors.

Below, `l₀, r₀` are the source vectors `packet n.src n.L` and `packet m.src m.L` of the two stable factors, and `l₁, r₁` are the target vectors `packet n.tgt n.M` and `packet m.tgt m.M`. The projection `Finsupp.lcomapDomain s` restricts a formal character on `U` to the source rank along the embedding `s`. Unfolding the definition of `test` gives `test S s f w = S.realize P.group (lcomapDomain s w) f`.

## The bilinear transfer

Applied to the test data `A₀`, `StarTransferTestsStatement` gives a bilinear map `T` from the two stable subspaces to `U →₀ ℂ`. It is `DividedTransfer.Compatible` with the restricted order-one operators of the two factors and `complexEnd F`, and it satisfies `A₀.eval j (T l r) = A₀.pair j l r` for every test `j` and all `l`, `r`. The map `T` and its compatibility are the fields `transfer` and `compatible` of `StarJacquetTransfer`. The two counting hypotheses are the fields `negative` and `positive`. Put `v₀ = T l₀ r₀`. The field `value` is the projection `lcomapDomain s v₀`.

## The source rank

The private lemma `project_rank` shows that the projection is a left inverse of `includeRank s`. The proof is by linear induction on finitely supported functions. On a singleton `single p c`, `includeRank s` gives `c • single (s p) 1`, and the restriction of this along `s` is `single p c`.

The private lemma `Graded.rank` shows `v₀ = includeRank s (lcomapDomain s v₀)`. By `A₀.separates` it suffices that every evaluation `A₀.eval j` takes the same value on both sides. `Graded` leaves two cases.

- If `A₀.eval j = test S s f`, then `A₀.eval j` reads a vector through its projection. The two sides have the same projection by `project_rank`.
- Otherwise `A₀.eval j` vanishes on the image of `includeRank s` and `A₀.pair j l₀ r₀ = 0`. Both sides vanish, since `A₀.eval j v₀ = A₀.pair j l₀ r₀`.

By definition `includeRank s` is `Finsupp.linearCombination ℂ (fun p => single (s p) 1)`, so this identity is the field `source`.

## Supported tests at both ends

The private lemma `expand` extends a finite expansion of a test on irreducible characters to all formal characters. Suppose `S.theta H π f = ∑ c_j * S.theta H π (k_j)` for every irreducible `π`. Then `S.realize H w f = ∑ c_j * S.realize H w (k_j)` for every `w`. The proof is by linear induction on `w` using `realize_single`.

The private lemma `Matched.formula` proves the field `prescribed` of `SourceTests`. Rewriting with `distribution_shift`, `weightedValue_single` and `weightedValue_eq` shows that the group index times `S.distribution P L (x + P.sArthur) f` is the realization at `f` of the packet vector `L.packetVector (mkQ x)`. Let `f` be supported at `x + P.sArthur`. `Matched` gives a finite expansion of `f` in supported tests `k_j`, with `k_j` matching a tensor `h_j` and evaluated by `A₀.eval (q_j) = test S s (k_j)`. By `expand`, both sides of the required identity expand in the `k_j` with the same coefficients. So it suffices to compare the terms. For the term `j`, the evaluation identity of `T` gives

`S.realize P.group (lcomapDomain s v₀) (k_j) = A₀.eval (q_j) v₀ = A₀.pair (q_j) l₀ r₀ = index * D.value h_j`,

using the paired value prescribed by `Matched`. ECR2 for `L` and `D`, applied to the supported test `k_j` and its matching tensor `h_j`, gives `D.value h_j = S.distribution P L (x + P.sArthur) k_j`. By the rewriting above, the right side times the index is the realization of the packet vector at `k_j`, so the terms agree.

The same lemma gives the field `target`. It is applied to the target embedding `d`, the data `E`, the vectors `l₁, r₁`, the evaluation identity `A₀.eval j (T l₁ r₁) = A₀.pair j l₁ r₁` and the ECR2 identity for `M` and `E`.

## The complementary component

The private lemma `Other.vanish` proves the field `other` of `SourceTests`. Take a full even orthogonal source and a test `f` on the component `P.family.det x + 1`. `Other` writes `test S s f` as a finite combination `∑ c_j * A₀.eval (q_j)` of evaluations with `A₀.pair (q_j) l₀ r₀ = 0`. Evaluate at `v₀` and use `A₀.eval (q_j) v₀ = A₀.pair (q_j) l₀ r₀`: the sum is zero. By the definition of `test`, the left side is the realization at `f` of the projection of `v₀`. This completes the ordinary transfer.
