# Transport of χ-data embeddings along a change of pinned lifts

Module `Langlands.Endoscopy.TransferFactor.ChiEmbeddingTransport`. It imports only
`Langlands.Endoscopy.TransferFactor.DeltaIIITwo`, for `dualAct`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§2.6 (pp. 18–19). An admissible embedding attached to χ-data is
`ξ_T(w) = r_p(w) n(ω_T(σ)) × w`, where `r_p` is the cochain of §2.5 for the gauge `p` of the
Borel subgroup and `n(ω_T(σ))` is the Tits representative of §2.1. In (2.6.1) LS replace the
Γ-splitting of `Ĝ` by a conjugate under a Γ-invariant `g`. In (2.6.2), Lemma 2.6.A, they replace
the Borel subgroup `B ⊇ T`. In both cases `ξ_T` is replaced by `Int g⁻¹ ∘ ξ_T`. The module
contains the matrix computation behind such statements. The comparison of the Tits
representatives and of the cochains for the two sets of data enters as hypotheses.

## Setting

The predicates are those of the module `ChiEmbedding`. There are two root pairings `P`, `P'` on
the same lattices `X`, `Y` and index type, with bases `b`, `b'`. There are torus embeddings
`j, j' : T̂ = Hom(Y, ℂ^×) → GL_n(ℂ)`, simple root homomorphisms `x`, `x'`, and one section `s₀`
of the matrix model `grp ⊆ GL_n(ℂ) × W`. `IsChiEmbedding grp P b … j x s₀ c` says that
`c(w) = j(r_p(w)) · m · s₀(w)`. Here `r_p = chiCochain … (basePositive P b) Λ S v₀ v₁` for some
choices `(Λ, S, v₀, v₁)` satisfying `IsChiChoice`, and `m` is a Tits representative with
`IsGaloisWeylTwist` at `w`.

## Results

* `eq_of_existsUnique_galoisWeylTwist`. Suppose `a` is the unique function `W → GL_n(ℂ)` such
  that every value `a w` is a representative with `IsGaloisWeylTwist` at `w`. Then every
  representative `m` at `w` equals `a w`.

  The proof changes `a` at the single point `w` to `m`. This gives another such function, so it
  equals `a` by uniqueness. This form of uniqueness is what `PinnedProductLaw` in the module
  `Cover.PinnedTitsProduct` provides (`∃! a, IsPinnedLift …`).

* `IsChiEmbedding.conj_of_twistConj` (pointwise form). The hypotheses are the following.
  * The two root pairings have the same set of roots (`pairingRootFinset P' = pairingRootFinset P`).
  * `Int h ∘ j = j'`.
  * For every `w` and every representative `m` for the old data at `w` (with some Weyl element
    `ω`), there are a Weyl element `ω'` and a representative `m'` for the new data at `w` with
    `Int h (m s₀(w)) = j'(g(w)) · m' s₀(w)`. Here `g` is a cochain of `W` in `T̂`. It may depend
    on `w` but not on `m`.
  * For all choices, the cochain of the old base times `g` is the cochain of the new base.

  Then `w ↦ h c(w) h⁻¹` is a χ-data embedding for `(P', b', j', x')` whenever `c` is one for
  `(P, b, j, x)`, with the same choices.

  Proof: write `c(w) = j(r(w)) m s₀(w)` and take `m'` as in the third hypothesis. Then
  `h c(w) h⁻¹ = (h j(r(w)) h⁻¹)(h m s₀(w) h⁻¹) = j'(r(w)) j'(g(w)) m' s₀(w)`, and
  `j'(r(w)) j'(g(w)) = j'(r(w) g(w))` is `j'` of the new cochain.

  For the case `P' = P`, `b' = b`, `j' = Int h ∘ j`, `x' = Int h ∘ x`, with `h` commuting with
  `s₀`, the third hypothesis holds with `g = 1` and `m' = h m h⁻¹`.

* `IsChiEmbedding.exists_conj_of_twistConj`. This is the same transport with a weaker last
  hypothesis. For every choice for the old data there must be a choice for the new data and some
  `t ∈ T̂` such that

  `r_p(w) · g(w) · t (w·t)⁻¹ = r'_{p'}(w)`,

  where `w·t = dualAct q ρY w t` is the action of `w` on `T̂`. The conclusion is that for some
  `t`, `w ↦ k c(w) k⁻¹` with `k = j'(t) h` is a χ-data embedding for the new data.

  Proof: as before, `k c(w) k⁻¹ = j'(t) j'(r(w) g(w)) m' s₀(w) j'(t)⁻¹`. The new
  representative `m'` satisfies `IsGaloisWeylTwist`, so `Int (m' s₀(w))` acts on `j'(T̂)` as `w`
  acts on `T̂`. Hence `m' s₀(w) j'(t⁻¹) = j'(w·t⁻¹) m' s₀(w)`, and `w·t⁻¹` is `(w·t)⁻¹`. The
  torus factors commute and combine to `j'(r(w) g(w) t (w·t)⁻¹)`, which is `j'` of the new
  cochain.

  The weaker form covers the case where the cochain identity holds only up to a coboundary. The
  conjugating element is then changed by an element `j'(t)` of the torus.

* `IsChiEmbedding.conj_of_pinnedLift` and `IsChiEmbedding.exists_conj_of_pinnedLift`. These are
  the two transports with the third hypothesis replaced by the following three:
  * every representative for the old data at `w` is `a w`;
  * `a' w` is a representative for the new data at every `w`;
  * `Int h (a(w) s₀(w)) = j'(g(w)) · a'(w) s₀(w)`.

  They follow from the pointwise forms with `m' = a' w`.
