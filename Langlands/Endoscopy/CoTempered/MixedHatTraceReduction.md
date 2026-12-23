# The single-block normalized side from the twisted character identity on `Î_{ψ₀}`

This module proves `mixedNormalizedSingleReduction : MixedNormalizedSingleReductionStatement`,
that is, `MixedHatTraceStatement → MixedNormalizedSingleStatement` (both statements are in
the module `Langlands.Endoscopy.CoTempered.MixedHatTrace`). It does not prove
`MixedHatTraceStatement` itself.

The argument is the last step of the proof of Proposition 4.5.2 in Atobe, Gan, Ichino,
Kaletha, Mínguez, Shin, *Local intertwining relations and co-tempered A-packets of classical
groups* (arXiv 2410.13504v3), printed p. 96: an action `θ̂_W` on `Î_{ψ₀}` with
`Î_{ψ₀} ⊠ θ̂_W = π_{ψ₀ᴬ} ⊠ θ_A + π_{ψ̂₀} ⊠ θ_A` induces Arthur's actions on both
constituents. The Lean proof makes this step explicit with Schur's lemma and the linear
independence of twisted characters.

## General lemmas (namespace `MixedOperators`)

Throughout, `G` is a totally disconnected locally compact group and `θ` an automorphism
of `G`; an operator `T` on a representation `ρ` *twists* `ρ` when
`T (ρ g x) = ρ (θ g) (T x)` for all `g`, `x`.

- `symm_twists`: the inverse of a twisting linear automorphism `A` of `π` satisfies
  `A⁻¹ (π (θ g) y) = π g (A⁻¹ y)`.
- `exists_eq_smul_of_twists`: if `π` is irreducible and admissible and `A` is a twisting
  linear automorphism, every twisting endomorphism `T` is `c • A` for some `c : ℂ`. Proof:
  `A⁻¹ ∘ T` is a `G`-endomorphism of `π`, hence a scalar by
  `admissibleSchur_scalarEndomorphism`.
- `exists_test_pair`: for a continuous involution `θ`, inequivalent irreducible admissible
  `δ`, `π` with twisting automorphisms `S`, `A`, and any `a b : ℂ`, some Schwartz–Bruhat
  function `f` has `twistedDistribution μ δ hδ S f = a` and
  `twistedDistribution μ π hπ A f = b`. Proof: the two representations form a family over
  `Bool` (by recursion on `Bool`, through the private carriers `pairCarrier`, `pairGroup`,
  `pairModule`), which is pairwise inequivalent, and `exists_twistedDistribution_test_values`
  (module `Langlands.BaseChange.TwistedCharacter.LinearIndependence`) applies with a
  compact open subgroup stable under `θ` from `exists_compact_openSubgroup_symm_mem`.
- `restrict_of_twistedDistribution`: let `E : MixedTransition.Extension δ I π` be an
  extension `0 → δ → I → π → 0` (inclusion `E.j`, quotient `E.q`) of inequivalent
  irreducible admissible representations, `I` admissible, `θ` a continuous involution,
  `S`, `A` twisting automorphisms of `δ`, `π`, and `M` a twisting endomorphism of `I` with
  `twistedDistribution μ I hI M = twistedDistribution μ δ hδ S + twistedDistribution μ π hπ A`
  for one Haar measure `μ`. Then `M (E.j x) = E.j (S x)` and `E.q (M v) = A (E.q v)`.
  Proof:
  1. `A⁻¹ ∘ E.q ∘ M ∘ E.j` is a `G`-map `δ → π`; it is bijective or zero
     (`Representation.IsIrreducible.bijective_or_eq_zero`), and bijectivity would make `δ`
     and `π` equivalent. So `E.q ∘ M ∘ E.j = 0`, and by exactness `M` maps the image of
     `E.j` into itself.
  2. With a left inverse `r` of `E.j`, `S' = r ∘ M ∘ E.j` satisfies
     `E.j (S' x) = M (E.j x)` and twists `δ`, so `S' = c • S` by
     `exists_eq_smul_of_twists`.
  3. With a right inverse `s` of `E.q`, `A' = E.q ∘ M ∘ s` satisfies
     `E.q (M v) = A' (E.q v)` (since `v - s (E.q v)` lies in the image of `E.j`, which `M`
     preserves and `E.q` kills) and twists `π`, so `A' = c' • A`.
  4. `twistedDistribution_shortExact` (module
     `Langlands.BaseChange.TwistedCharacter.Exactness`) gives
     `twistedDistribution μ I hI M = c • Θ_S + c' • Θ_A` with
     `Θ_S = twistedDistribution μ δ hδ S`, `Θ_A = twistedDistribution μ π hπ A`, using
     `twistedDistribution_smul`. Comparing with the hypothesis at the test functions of
     `exists_test_pair` with values `(1, 0)` and `(0, 1)` gives `c = 1` and `c' = 1`.
- `trace_eq_of_lClassOf_eq`: two L-representations with the same class `lClassOf` are
  conjugate by some `g`, so their traces agree at every point.

## The single block (section `Single`)

- `not_equiv_single`: for a family `X` over `Fin 1` whose block `X k` has the shape
  `MixedOperators.Shape (X k)` (`φ₀ ⊠ S₂` with `e = dim φ₀ > 0`), a full correspondence
  `c`, and Arthur rows `tgt` of `fun j => swapRep (X j)` and `sub` of
  `Function.update (fun j => swapRep (X j)) k (diagonalA (X k))`, the representations
  `sub.rep` and `tgt.rep` are not equivalent. Proof: an equivalence gives equal automorphic
  classes (`Correspondence.automorphicClassOf_eq_iff`); the classes are the images of the
  L-classes of the two rows under `GLNormalization.onLClasses`, which is injective because
  `c` is rankwise bijective (`IsFullCorrespondence`), `GLNormalization.parameterDual` is an
  involution and `localWDClass` is injective (`localWDClass_injective`). So the two
  L-parameters have equal classes and, by `trace_eq_of_lClassOf_eq`, equal traces at the
  point `(1, -1)` of `W_E × SL₂(ℂ)`. There the L-parameter attached to `diagonalA (X k)` is
  the identity, with trace `d k`, and the one attached to `swapRep (X k)` is
  `X k ((1, 1), -1)`, whose trace is `e · (-2)` by the trace condition of `Shape`, since
  `φ₀` is trivial on the Arthur factor (`Shape.tempered`) and the standard representation
  of `SL₂(ℂ)` has trace `-2` at `-1`. Then `d k + 2e = 0`, contradicting `e > 0`.
- `normalizer_single`: for a family over `Fin 1`, `MixedSign.normalizer lift ψ μ X k A` is
  the constant function `1`: it is the inverse of a product over
  `Finset.univ.erase k = ∅`.

## The main theorem

`mixedNormalizedSingleReduction` takes the hypothesis `MixedHatTraceStatement` and the data
of `MixedNormalizedSingleStatement`, and fixes the topological and Borel structures of
`GL_N(E)`, `N = ∑ j, d j`, from `fieldData F E`.

1. The hypothesis, applied to the same data, gives an operator `M` on
   `Î₀ = pairModel h₃ h₃ h₀ base.rep base.rep (-(1/2)) (1/2)` twisting `Î₀` by
   `glTwist σ N hσ`, with the twisted character identity for all admissibility proofs and
   all Haar measures.
2. `sub.rep` and `tgt.rep` have finite length (`sub.finite`, `tgt.finite`), hence are
   admissible by `glFiniteLengthAdmissibility`; `Î₀`, the middle term of `ext`, is
   admissible by `isAdmissible_of_extension`.
3. `glTwist σ N hσ` is continuous (`continuous_glTwist`) and involutive
   (`glTwist_involutive`). `restrict_of_twistedDistribution`, with the Haar measure
   `Measure.haar`, the irreducibility of the two rows, `not_equiv_single`, and the twisting
   automorphisms `sub.action`, `tgt.action` (fields `sub.twists`, `tgt.twists`), shows that
   `M` restricts to `sub.action` on the image of `ext.j` and induces `tgt.action` through
   `ext.q`.
4. By `normalizer_single` both normalizers are `1`. The structure
   `MixedOperators.Normalized` is given by the constant families `middle z = M` and
   `diagonal z = sub.action`; their regularity (`MixedTransition.Regular`) is
   `analyticAt_const`, `normalized` is the twisting property of `M`, `onQuot` and
   `natural` are step 3, and `onDiag` holds by definition.
