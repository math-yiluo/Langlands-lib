# The twisted character of `Î_{ψ₀}` in the mixed comparison on `GL_N(E)`

This module states the twisted character identity on the induced representation
`Î_{ψ₀}` that AGIKMS use for the single mixed block of the induction side
`MixedOperators.Normalized`, and the reduction of `MixedNormalizedSingleStatement`
(module `Langlands.Endoscopy.CoTempered.MixedNormalized`) to it. It defines a predicate
and two statements and proves none of them.

The source is the proof of Proposition 4.5.2 in Atobe, Gan, Ichino, Kaletha, Mínguez,
Shin, *Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv 2410.13504v3), cited below as AGIKMS, printed pp. 94–96; the identity is the
displayed equation on p. 96.

## `MixedOperators.TwistedTraceSum`

For a totally disconnected locally compact group `G` with an automorphism `θ`, smooth
representations `δ` on `U`, `I` on `V` and `π` on `W`, and linear automorphisms `S` of
`U` and `A` of `W`, `MixedOperators.TwistedTraceSum θ δ I π S A` says: there is an
endomorphism `M` of `V` with

- `M (I g x) = I (θ g) (M x)` for all `g` and `x` (the convention of the fields
  `twists` of `MixedOperators.ArthurRow` and `normalized` of `MixedOperators.Normalized`),
  and
- for all proofs that `I`, `δ` and `π` are admissible and every Haar measure `μ` on `G`,
  `twistedDistribution μ I hI M = twistedDistribution μ δ hδ S + twistedDistribution μ π hπ A`.

Here `twistedDistribution μ ρ hρ T` (module `Langlands.BaseChange.TwistedCharacter.Basic`)
sends a Schwartz–Bruhat function `f` to the trace of the finite-rank operator
`ρ(f) ∘ T`. Admissibility is a proposition, so the quantification over its proofs only
makes the distributions meaningful; in the application all three representations have
finite length and hence are admissible.

## `MixedHatTraceStatement`

The binders are those of `MixedNormalizedSingleStatement` except the self-dual pair `ψ`,
`μ` and its self-duality (they enter the target only through the normalizers) and the
extension `ext` (the identity concerns `Î₀` itself):

- a `p`-adic field `F` with an extension `E` and `lift`, with
  `lift = none → E = baseExtension F`;
- a family `X` over `Fin 1` of A-parameters of common parity `ε` whose block `X k` has
  the shape `MixedOperators.Shape (X k)`, that is `X k = φ₀ ⊠ S₂` with `φ₀ = hX.base`
  irreducible, tempered and of dimension `hX.e > 0`, and positive dimensions `d j`;
- the pinned twist `σ`, `hσ : σ * σ = 1`, continuous, with `σ = 1 ↔ lift = none`, an
  additive character `ψW` fixed by `σ`, and a full correspondence `c`
  (`Correspondence.IsFullCorrespondence`);
- Arthur rows (`MixedOperators.ArthurRow`) `tgt` of the swapped family
  `fun j => swapRep (X j)`, `sub` of `Function.update (fun j => swapRep (X j)) k
  (diagonalA (X k))` and `base` of the one-block family `fun _ => swapRep φ₀`;
- the positivity and sum identities `h₃ : 0 < ∑ _ : Fin 1, hX.e` and
  `h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ j, d j`; each has at most one proof.

With `N = ∑ j, d j`, the topology of `E` and the topological-group, Hausdorff, locally
compact and totally disconnected structures of `GL_N(E)` taken from `fieldData F E`, the
Borel σ-algebra on `GL_N(E)`, and
`Î₀ = MixedOperators.pairModel h₃ h₃ h₀ base.rep base.rep (-(1/2)) (1/2)`, the
conclusion is

`MixedOperators.TwistedTraceSum (glTwist σ N hσ) sub.rep.representation
  Î₀.representation tgt.rep.representation sub.action tgt.action`.

So some operator on `Î₀` intertwining `Î₀` with its twist by the pinned involution
`glTwist σ N hσ` has, for every Haar measure, twisted distribution the sum of the
twisted distributions of Arthur's actions on `sub.rep` and on `tgt.rep`.

### Correspondence with AGIKMS

In AGIKMS, `ψ₀ = φ₀ ⊠ S₂` and
`Î_{ψ₀} = π̂_{φ₀}|·|^{-1/2} × π̂_{φ₀}|·|^{1/2}`; `base.rep` is `π̂_{φ₀} = π_{swapRep φ₀}`,
so `Î₀` is this induced representation. Its constituents are `π_{ψ₀ᴬ}` (`sub.rep`,
`ψ₀ᴬ = diagonalA (X k)`) and `π_{ψ̂₀}` (`tgt.rep`, `ψ̂₀ = swapRep (X k)`), and `sub.action`,
`tgt.action` are Arthur's actions `θ_A`. On p. 96 AGIKMS apply twisted Aubert duality to
the identity `I_{ψ₀} ⊠ θ_W = π_{ψ₀ᴰ} ⊠ θ_A + π_{ψ₀} ⊠ θ_A` for the standard module, using
Proposition 4.1.3, Proposition 4.5.1 (which assumes their Hypothesis 4.4.2, as does
Proposition 4.5.2) and `r(ψ₀ᴰ) = r(ψ₀)`, and obtain

`Î_{ψ₀} ⊠ θ̂_W = π_{ψ₀ᴬ} ⊠ θ_A + π_{ψ̂₀} ⊠ θ_A`

in the Grothendieck group `R(G̃L_N(E))` of twisted representations, for some action
`θ̂_W` on `Î_{ψ₀}`. The twisted character is additive on this Grothendieck group, so the
identity gives the equality of twisted distributions with `M = θ̂_W`. The Lean statement
asks only for that consequence: an intertwining operator, not necessarily invertible or
normalized, with the twisted character identity.

## `MixedNormalizedSingleReductionStatement`

`MixedNormalizedSingleReductionStatement` is the implication
`MixedHatTraceStatement → MixedNormalizedSingleStatement`, at the same universe levels.
It expresses the last step of the AGIKMS argument for a single mixed block: the constant
families `middle z = M` and `diagonal z = sub.action` give the induction side
`MixedOperators.Normalized`, once one knows that `M` restricts to `sub.action` on the
submodule and induces `tgt.action` on the quotient. That restriction property follows
from the twisted character identity because `sub.rep` and `tgt.rep` are non-isomorphic
irreducible constituents of multiplicity one, whose twisted characters are linearly
independent.

## Formulation

- `MixedOperators.TwistedTraceSum` is a separate definition so that the operator on
  `Î₀` is never applied to a vector of `pairModel` inside the statement; the statement
  only instantiates it.
- The identity is asserted for every Haar measure; the twisted distributions of all three
  terms scale in the same way under a change of Haar measure, so this is equivalent to
  asserting it for one.
