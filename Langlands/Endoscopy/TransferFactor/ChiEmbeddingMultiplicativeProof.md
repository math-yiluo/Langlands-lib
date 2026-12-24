# Proof of the multiplicativity of the χ-data embeddings (Langlands–Shelstad §2.6)

Module `Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicativeProof`. It proves
`ChiEmbeddingMultiplicativeStatement` of
`Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicative`. The theorem is
`Langlands.Endoscopy.TransferFactor.chiEmbeddingMultiplicative`, with the universe parameters
`u, v, w, x, y` of the statement.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.6 (p. 19 of the PDF): `ξ_T(w) = r_p(w) n(ω_T(σ)) × w` is a homomorphism `ᴸT → ᴸG`,
because the multiplication defect of `w ↦ n(ω_T(σ)) × w` is the 2-cocycle `t_p` of the gauge of
the base (Lemma 2.1.A, §2.1) and the coboundary of `r_p` is `t_p` (Lemma 2.5.A, §2.5). The Lean
proof follows this argument.

## Declarations

In the namespace `Langlands.Endoscopy.TransferFactor.IsGaloisRootPairing`, for
`hP : IsGaloisRootPairing ρX ρY P`:

* `rootIdx hP σ i`: the index of the root `σ α_i`, chosen by the field `root` of `hP`;
  `root_rootIdx`, `coroot_rootIdx` say that `σ` sends `α_i` and `α_i^∨` to the root and coroot
  of index `rootIdx hP σ i`. `rootIdx_mul` and `rootIdx_one` follow from the injectivity of
  `P.root`; `rootPerm hP σ` is the resulting permutation of `ι`, with inverse `rootIdx hP σ⁻¹`.
* `aut hP σ : RootPairing.Aut P`: weight map `ρX σ`, coweight map `ρY σ⁻¹`, index permutation
  `rootPerm hP σ`. The two maps are transposed because the pairing is Galois invariant (field
  `pairing` of `hP`); they are bijective with inverses `ρX σ⁻¹` and `ρY σ` (`bijective_apply`).
* `autHom hP : Γ →* RootPairing.Aut P`, the action of `Γ` on the root pairing;
  `autHom_coweightMap` (its coweight maps are `ρY σ⁻¹`, by definition) and
  `root_autHom_indexEquiv` (`α_{σ i} = ρX σ α_i`).

In the namespace `Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicative`:

* `mul_eq_of_mul_inv_eq`: in a commutative group, `a b c⁻¹ = g` and `g⁻¹ = g` give
  `a b g = c`.
* `basePositive_root_iff`: `basePositive P b (P.root k) ↔ b.IsPos k`. Both lattices are
  reflexive because `P.toLinearMap` is a perfect pairing, so
  `Langlands.Group.RootBase.isPos_iff_coroot_mem_closure` applies.
* `titsSign_eq_gaugeTwoCocycle`: for `H : DualTits.TwistData grp P b ρY hP.autHom q j x s₀`,
  the multiplication defect `titsSign b (H.omega u) (weylConj P (H.aut u) (H.omega v))` of the
  twisted sections equals `gaugeTwoCocycle ρX P.toLinearMap (pairingRootFinset P)
  (basePositive P b) (q u) (q v)`. `DualTits.TwistData.titsSign_eq` writes the defect as a
  product over the indices `β` of `P`; reindexing `pairingRootFinset P = univ.map P.root`
  (`Finset.filter_map`, `Finset.prod_map`), `root_autHom_indexEquiv` and
  `basePositive_root_iff` match the conditions term by term.

## Proof of `chiEmbeddingMultiplicative`

Let `c` be the matrix part of a χ-data embedding, with χ-data `χ` and choices
`(Λ, S, v₀, v₁)`, and let `r` be the cochain
`chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁`.

1. **Twist data.** With `δ = hP.autHom`, the splitting, the simple lifts and the hypothesis
   `IsChiEmbedding` give `H : DualTits.TwistData grp P b ρY δ q j x s₀`. The field `delta`
   holds by definition. For `stable`, `IsChiEmbedding` gives at each `w` some `ω` and `m` with
   `IsGaloisWeylTwist … w ω m`; `DualTits.eq_tits` gives `m = n(ω)`, and comparing the second
   clause of `IsGaloisWeylTwist` with `DualTits.tits_conj` at `ω⁻¹ σ_w t` gives
   `s₀(w) j(t) s₀(w)⁻¹ = j(ω⁻¹ σ_w t)`.
2. **The embedding.** By `DualTits.TwistData.eq_of_isGaloisWeylTwist`, the `m` of every `w` is
   `H.lift w`, so `c(w) = j(r(w)) · (H.lift w · s₀(w))`.
3. **Conjugation.** The second clause of `IsGaloisWeylTwist` for `H.lift w`
   (`DualTits.TwistData.isGaloisWeylTwist`) gives
   `(H.lift w · s₀(w)) j(t) (H.lift w · s₀(w))⁻¹ = j(dualAct q ρY w t)`.
4. **Signs.** `ChiCochainCoboundary.chiCochainCoboundary_basePositive` (LS 2.5.A) gives
   `r(u) · u(r(v)) · r(uv)⁻¹ = t_p(σ_u, σ_v)`, and `t_p(σ_u, σ_v)` is its own inverse
   (`ChiCochainCoboundary.gaugeTwoCocycle_eq_sgnProd`, `ChiCochainCoboundary.sgnProd_inv`), so
   `r(u) · u(r(v)) · t_p(σ_u, σ_v) = r(uv)` (`mul_eq_of_mul_inv_eq`).
5. **Product.** By steps 2 and 3,
   `c(u) c(v) = j(r(u)) j(u(r(v))) (H.lift u · s₀(u)) (H.lift v · s₀(v))`.
   `DualTits.TwistData.lift_mul_lift` (LS 2.1.A) rewrites the last product as
   `j(titsSign …) (H.lift (uv) · s₀(uv))`, and `titsSign_eq_gaugeTwoCocycle` and step 4 give
   `c(u) c(v) = j(r(uv)) (H.lift (uv) · s₀(uv)) = c(uv)`.

## Checks

The module compiles with no errors or warnings; `chiEmbeddingMultiplicative` depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.
