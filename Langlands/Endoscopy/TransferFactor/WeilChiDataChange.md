# Independence of Δ₀ under a change of χ-data

`Langlands.Endoscopy.TransferFactor.Weil.deltaZeroChiDataChange` proves
`Weil.DeltaZeroChiDataChangeStatement` from [WeilRelativeSteps](WeilRelativeSteps.md).
Assume `Weil.IsQuasiSplitTransferData` and let `γ_G` be strongly regular. Suppose that
`c` and `c' = { c with chi := χ', weilChi := χw' }` are both admissible for the same
pair `(γ_H, γ_G)`. Then `deltaZero` has the same value at `c` and `c'`.

This is the χ-data step of R. P. Langlands and D. Shelstad, *On the definition of
transfer factors*, Math. Ann. 278 (1987), Theorem 3.7.A and the remark following its
proof (PDF pp. 28–29).

## The class and value of Δ_III₂

The proof supplies both hypotheses of
[`deltaZeroChiDataChangeReduction`](WeilChiDataChangeReduction.md).
First `deltaIIITwoChoicePinnedFromRepin` applies repinning and
`deltaIIITwoChoiceRootDatum` to realize the splittings of admissible choices in
pinned dual groups. Then `deltaIIITwoChoiceCoherenceFromPinned` uses existence
and uniqueness of the simple Tits representatives, their braid relations and
`ChiChoiceChange.chiChoiceChange` to obtain coherence of the χ-data embeddings on
both sides. Finally `deltaIIITwoFromCoherence` gives the cocycle class and value
results of §3.5. The reduction uses the cocycle assertion at `c` and uniqueness of
the value at `c'`.

## The five factors

Let `T = c.torus`, let `γ` be the rational point given by `c.image`, and write
`R_H ⊆ R` for the roots from `H` among the roots of `T` in `G`. Put
`ζ_α = χ'_α / χ_α`. For a set `Λ` of representatives of the orbits in `R` under
the Weil action and negation, set

\[
 U=\prod_{\alpha\in\Lambda,\ \alpha\notin R_H} V(\alpha).
\]

Here `V` is `chiChangeValue`. For an asymmetric root it is `ζ_α(α(γ))`.
For a symmetric root it is `ζ_α(d)` with `d = rootArgumentUnit c.aData γ α`,
where `α(γ) = d/τ(d)` for the nontrivial automorphism of `F_α/F_{±α}`.

* **Δ_I, Δ_III₁ and Δ_IV** are unchanged by definition. Replacing the two
  χ-data fields leaves every argument of `deltaI`, `deltaIIIOne` and `deltaIVOf`
  fixed.
* **Δ_II** acquires the multiplier `U` by `deltaII_chiChange` (Lemma 3.3.D,
  PDF p. 25) when all root arguments outside `R_H` are nonzero. Density of the
  Weil image gives the required equality of Weil and Galois orbits on characters
  of `T`. Lean treats a zero root argument separately. In that case
  `deltaII_eq_zero` makes both Δ_II values zero, so both Δ₀ values vanish.
* **Δ_III₂** acquires `U⁻¹` (Lemma 3.5.A, PDF p. 27, using (2.6.3)).
  Take a witness `a` with `Δ_III₂(c) = ⟨a, γ⟩`. By
  `IsDeltaIIITwoCocycle.chiChange` the new witness is `z_H · a · z_G⁻¹`,
  where `z_H` and `z_G` are the products of orbit cochains for the quotient
  of the Weil forms on `R_H` and `R`. Value uniqueness identifies its pairing
  with `Δ_III₂(c')`. Multiplicativity of the pairing and
  `Toral.IsTorusCorrespondence.pair_orbitCochain_div` evaluate each orbit
  contribution as `V(α)` using the `orbit` field at `T`. The product for `H`
  cancels the part of the product for `G` over `R_H`, leaving `U⁻¹`.

Since `U` is a complex unit, the two multipliers cancel in
`Δ₀ = Δ_I Δ_II Δ_III₁ Δ_III₂ Δ_IV`.
