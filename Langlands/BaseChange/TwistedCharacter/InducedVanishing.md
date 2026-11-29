# Twisted trace vanishing for compact-quotient smooth induction

Module `Langlands.BaseChange.TwistedCharacter.InducedVanishing`, declaration
`Langlands.BaseChange.twistedDistribution_smoothInduced_eq_zero_of_vanishes_on_twistedConjugates`.

## Statement

Let `G` be a totally disconnected locally compact Hausdorff topological group with its Borel
σ-algebra, `μ` a left-invariant measure on `G` that is finite on compacts, and `θ` an
automorphism of `G` of finite order `d > 0` (`θ ^ d = 1`), continuous with continuous inverse.
Let `P` be a subgroup with `θ g ∈ P ↔ g ∈ P` and compact left quotient `P \ G`, `p : P →* M` a
homomorphism and `θM` an automorphism of `M` with `p(θ y) = θM(p y)`. Let `Ξ` be a
representation of `M` on a complex vector space `X` with an isomorphism `B : Ξ ≅ Ξ ∘ θM`, and
suppose the unnormalized smooth induction `Induction.smoothInduced P (Ξ ∘ p)` is admissible. If a
Schwartz–Bruhat function `f` satisfies `f(x⁻¹ y θ(x)) = 0` for all `x ∈ G` and `y ∈ P`, then

`twistedDistribution μ _ _ (inducedTwistedIntertwiner θ … Ξ B) f = 0`,

that is, `tr(Ind(f) ∘ ι(B)) = 0`, where `ι(B)` is the induced intertwiner
`(ι(B) s)(g) = B(s(θ⁻¹ g))` (`Langlands.BaseChange.inducedTwistedIntertwiner`, module
`Langlands.BaseChange.TwistedPaleyWiener`).

No irreducibility of `Ξ` or of the induction is assumed.

## Proof

1. **Level.** `Hecke.TestFunction.commonCompactOpenBiInvariance` gives a compact open subgroup
   under which `f` is bi-invariant, and `exists_invariantCompactOpen_le` shrinks it to a
   `θ`-stable compact open subgroup `K`.
2. **Reduction to `K`-fixed vectors.** The operator `Ind(f) ∘ ι(B)` takes values in the
   `K`-fixed space `E` (`Hecke.integratedAction_mem_fixedVectors`), so by
   `FiniteRankEnd.trace_eq_subspace` its finite-rank trace is the trace of the induced
   endomorphism `T` of `E`. Here `ι(B)` maps `E` to itself because `K` is `θ`-stable
   (`fixedVectorsTwistEquiv`).
3. **Double-coset coordinates.** Compactness of `P \ G` gives finitely many representatives `t`
   of `P \ G / K` (`exists_finset_doubleCoset_representatives`), and
   `Induction.fixedEvaluationEquiv` (module `Langlands.Representation.Induction.FixedVectorModel`)
   identifies `E` with `∏_{x ∈ t} D_x`, where `D_x` is the space of vectors of `X` fixed by
   `P ∩ x K x⁻¹` under `Ξ ∘ p`. Each `D_x` embeds in the product, which is finite-dimensional by
   admissibility, so each `D_x` is finite-dimensional. Conjugating `T` by this identification
   gives an endomorphism `U` of the product.
4. **Diagonal blocks vanish.** A vector `v` placed at the coordinate `x` corresponds to the
   section `s = Induction.fixedDoubleCosetSection … x v`, supported in `P x K`. By
   `Hecke.fixedLevelActionSamples_action`, the `x`-coordinate of `U(v)` is a finite sum over
   sampled points `g` with coefficients proportional to `f(g)` and values
   `(ι(B) s)(x g) = B(s(θ⁻¹(x g)))` (`eval_inducedTwistedIntertwiner`). If `s(θ⁻¹(x g)) ≠ 0`,
   then `θ⁻¹(x g) = a x k` with `a ∈ P` and `k ∈ K`
   (`Induction.compactDoubleCosetSection_support_subset`), so `g = x⁻¹ θ(a) θ(x) θ(k)` with
   `θ(a) ∈ P` and `θ(k) ∈ K`. Right `K`-invariance of `f` and the hypothesis at
   `x⁻¹ θ(a) θ(x)` give `f(g) = 0`. Hence every sample contributes zero.
5. **Trace.** Writing `U` as the sum over `x` of `U ∘ incl_x ∘ proj_x` and using
   `tr(U ∘ incl_x ∘ proj_x) = tr(proj_x ∘ U ∘ incl_x)` (`LinearMap.trace_comp_comm'`), the trace of
   `U` is the sum of the traces of the diagonal blocks, which are zero by step 4. Since the trace
   is invariant under conjugation (`LinearMap.trace_conj'`), the trace of `T` is zero.

## Provenance

This is the twisted analogue of `Langlands.Induction.distribution_smoothInduced_eq_zero_of_vanishes_on_conjugates`
(module `Langlands.Representation.Induction.CharacterVanishing`), whose diagonal support
calculation it follows, with the support condition on the `θ`-twisted conjugates
`x⁻¹ y θ(x)`. The same fixed-vector coordinates are used in
`Langlands.BaseChange.twistedInducedTest` (module `Langlands.BaseChange.TwistedCharacter.InducedTest`).
The induced intertwiner is the operator of Henniart–Lemaire (2011), II.4.4 (printed p. 85), and
the vanishing is the trace-level form of the support statement in II.4.5 (3) (printed
pp. 86–88).
