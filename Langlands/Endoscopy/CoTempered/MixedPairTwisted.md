# Twisted normalized operators on two-block inductions of `GL_N(E)`

This module defines the twisted normalized intertwining operators that appear in the proof
of AGIKMS Proposition 4.5.2 (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*, arXiv 2410.13504,
proof of the inductive step). It contains definitions only.

## The operator `R̃_P(θ ∘ w, ·)` and its normalization

For blocks `π` of a block shape `D` of `GL_n(F)` with `θ`-twisted automorphisms of the
blocks, AGIKMS (§1.9, before Theorem 1.9.1) write the twisted normalized operator as

`R̃_P(θ ∘ w, π̃) = I_P(π̃(w ⋊ θ)) ∘ θ* ∘ R_P(θ(w), π, ψ)`:

the pullback `θ*` along the pinned twist, the normalized intertwining operator
`R_P(θ(w), π, ψ) = r(w, π, s)⁻¹ M(w, π, s)` of Mœglin–Waldspurger at the given exponents,
and the map induced by the block automorphisms. In the Library this is
`TwistedGL.IsTwistedValue F c hc hcont ψ ν D π' π s w e U`: `U` equals
`induceBlocks e ∘ R ∘ P.equiv`, where `P : TwistedGL.PinnedPullback` is the pinned pullback
of `I(π, s)` (onto the induction of `TwistedGL.thetaBlocks` on the reversed shape at
`TwistedGL.thetaParameter s`), `R` is the normalized value of `M(w, ·)` there
(`TwistedGL.IsNormalizedTo`), and `e : TwistedGL.BlockEquivalences` are the block
isomorphisms `π' i ≅ π i`.

In the proof of Proposition 4.5.2 the same operator is used on an induction whose second
block `Î_{ψ₀}` is reducible, normalized by the factor of the irreducible block it replaces:
"the operator `R_P(θ(w), π_{ψ̂'} ⊠ π_{ψ̂₀}, ψ)` can be extended to a meromorphic family of
normalized intertwining operators on `π_{ψ̂'}|·|^{s'} × Î_{ψ₀}|·|^s`". The definitions below
make this explicit by separating the blocks `π` that are induced from *reference blocks* `ρ`
of the same shape whose Rankin–Selberg factors define the normalizing factor.

- `IsReferenceNormalizedPresentation F ψ ν σ π ρ P`: the rational family `P` presents
  `r(σ, ρ, ·)⁻¹ M(σ, π, ·)`. Here `M(σ, π, ·)` is presented for the self-dual Haar measure
  `ν` of `ψ` (`NormalizedIntertwining.IsSelfDualUnnormalizedPresentation`), and `r(σ, ρ, ·)`
  is the quotient `normalizingNumerator / normalizingDenominator` built from the
  Rankin–Selberg L-polynomials and ε-monomials of the pairs `ρ_i × ρ̃_j`, `(i, j)` an
  inversion of `σ` (`NormalizedIntertwining.IsInversionPairFactors F ψ ν σ ρ L e`). The
  relation between `P` and the unnormalized presentation is the one of
  `NormalizedIntertwining.IsNormalizedPresentation`, which is the case `ρ = π`.
- `IsReferenceNormalizedTo F ψ ν σ ρ A`: `A` is the value at `s` of a family as above, with
  its target named explicitly; as in `TwistedGL.IsNormalizedTo` (the case `ρ = π`), the
  target may differ from `I(σ π, σ s)` only by transport along equalities of the shape, the
  blocks and the parameter.
- `IsReferenceTwistedValue F ψ ν c hc hcont D π' π ρ s w e U`: the three factors of
  `TwistedGL.IsTwistedValue`, with the normalized value replaced by the value normalized by
  the pair factors of the pulled-back reference blocks `TwistedGL.thetaBlocks … D ρ`. For
  `ρ = π` it is `TwistedGL.IsTwistedValue` with the arguments in a different order.

## Two blocks over `E`

Over a finite extension `E` of the `p`-adic field `F`, the representations are those of
`MixedSign.Space F E n`, the topological data of `E` are `fieldData F E` (definitionally
those of the `p`-adic field `E.asPadicField`), and `σ` is a continuous automorphism of `E`
over `F` with `σ * σ = 1`, with pinned twist `glTwist σ n hσ` of `GL_n(E)`; the pinned
twist is an involution.

- `twistedBlocks σ hσ hc π`: the blocks `π_i ∘ θ`, each pulled back along the pinned twist
  `glTwistContinuous σ (D.size i) hσ hc` of its own rank.
- `twistEquiv σ hσ hc π α hα`: a linear automorphism `α` of `π` with
  `α (g · x) = θ g · α x`, viewed as an isomorphism of representations `π ∘ θ ≅ π`. The
  intertwining identity uses `θ (θ g) = g`.
- `pairBlocks ha hb h P Q`: the blocks `(P, Q)` of the ordered two-block shape
  `BlockShape.ofPair a b ha hb h`, `a + b = N`; this is the block family of
  `MixedOperators.pairModel ha hb h P Q s t`.
- `pairEquivalences σ hσ hc ha hb h P Q αP hP αQ hQ`: the block equivalences
  `P ∘ θ ≅ P`, `Q ∘ θ ≅ Q` given by `θ`-twisted automorphisms `αP`, `αQ`.
- `IsPairTwistedValue σ hσ hc ψW ν ha hb h P ρP Q ρQ αP hP αQ hQ U`: `U` is
  `R̃_P(θ ∘ w, ·)` on `pairModel ha hb h P Q 0 0 = P × Q` at the exponents `(0, 0)`, with
  `w` the transposition of the two blocks, block actions `αP` and `αQ`, and normalized by
  the pair factors of the reference blocks `(ρP, ρQ)`; that is,
  `IsReferenceTwistedValue` for the `p`-adic field `E.asPadicField`, the automorphism `σ`
  over `F`, the self-dual measure `ν` of `ψW`, the blocks `twistedBlocks (pairBlocks P Q)`
  and `pairBlocks P Q`, the reference blocks `pairBlocks ρP ρQ`, the parameter `![0, 0]`,
  `w = Equiv.swap 0 1` and `pairEquivalences`. For `(ρP, ρQ) = (P, Q)` it is the operator
  `R̃_P(θ ∘ w, P̃ ⊠ Q̃)` of AGIKMS.

The universe arguments of `pairModel`, `pairBlocks`, `twistedBlocks` and
`pairEquivalences` are written explicitly in this module and in its users: with implicit
universes the elaborator leaves universe metavariables that coercions cannot assign and
then unfolds the induced representations.
