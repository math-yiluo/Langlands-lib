# Irreducibility of two Speh blocks from holomorphy of both operators

`SpehPairAssembly.spehPairIrreducibilityCriterion` proves `SpehPairIrreducibilityCriterionStatement`
(Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.5,
Lemma (ii), the implication "⇐", printed p. 613, over a `p`-adic field).

Let `δ`, `δ'` be irreducible unitarizable square-integrable representations, `J = (J_0, J_1)`
blocks isomorphic to the images of the longest normalized operators at the centered
exponents `k/2 - j` and `k'/2 - j`, `σ` the transposition and `s ∈ ℂ²`, with `N(σ, J, ·)`
holomorphic at `s` and `N(σ, σJ, ·)` holomorphic at `σs`. The proof has three steps.

1. In `exists_spehHead_of_normalizedValue`, the real parts `k/2 - j` decrease strictly
   with `j` inside each block. Hence `strictLanglandsQuotientImage` identifies the
   image of the longest operator as the irreducible head of `I(δ, …, δ; k/2, …, -k/2)`.
   With the segment `Δ` of `δ` (`SpehDatum.exists_segmentHead`) and the identification of
   this induced representation with the standard module of the centered multisegment
   (`SpehDatum.segmentProductDatum_induced`, `twistedProductInduced_eq_induced_real`), `J_0`
   is a Langlands head of `spehSegmentMultisegment Δ (k + 1)`. Since `δ` is unitarizable,
   `Δ` has center `0` (`hasCenter_zero_of_cast`). The same holds for `J_1`.
2. Applying `nonempty_inducedEquiv_of_holomorphic` with `normalizedCocycle` and
   `σ⁻¹ = σ` gives `I(J, s) ≅ I(σJ, σs)`,
   that is, `J_0[s_0] × J_1[s_1] ≅ J_1[s_1] × J_0[s_0]`. By `exists_complexTwist_spehHead`,
   `J_0[s_0]` and `J_1[s_1]` are Langlands heads of centered multisegments of segments with
   centers `Re s_0` and `Re s_1`.
3. In `induced_isIrreducible_of_spehHeads`, if `Re s_1 ≤ Re s_0`, then
   `prod_isIrreducible_of_reverseEquiv` (through `prod_isIrreducible_of_functorReverseEquiv`)
   applies to `J_0[s_0] × J_1[s_1]`. Otherwise it applies to `J_1[s_1] × J_0[s_0]` on
   `GL_(b+a)`, and the isomorphism of step 2 and the cast comparisons of
   `SpehPairOperatorSide` carry irreducibility back to `I(J, s)`. The blocks are irreducible
   and admissible (`isIrreducible_isAdmissible_of_isLanglandsHead`), as the operator
   statements require.

The two holomorphy hypotheses enter through the cocycle relation in step 2.
The strict inequalities in step 1 hold independently of the order of the two
outer real parts, so the argument also covers `Re s_0 = Re s_1`.
