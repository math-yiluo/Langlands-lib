# Representations with Arthur's action on `GL_N(E)`

This module states two facts about the general linear groups `GL_N(E)` that occur in the
mixed comparison of AGIKMS Proposition 4.5.2 (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv 2410.13504, cited below as AGIKMS). It does not prove them.

- `ArthurRowStatement`: every conjugate-self-dual family of A-parameters of positive total
  degree has a representation with Arthur's action, in the sense of
  `MixedOperators.ArthurRow`.
- `ShapeParityStatement`: if a block of shape `φ₀ ⊠ S₂` is conjugate-self-dual of parity
  `ε`, then `swapRep φ₀` is conjugate-self-dual of parity `-ε`.

The proof of Proposition 4.5.2 works with the representations `π_{ψ̂'}`, `π_{ψ₀ᴬ}`,
`π_{ψ̂'} × π_{ψ₀ᴬ}` and `π̂_{φ₀}` together with Arthur's twisted actions on them, besides
`π_ψ` and `π_ψ̂`. The statements in `Langlands.Endoscopy.CoTempered.MixedNormalized` take
these as `MixedOperators.ArthurRow`s; the first statement here supplies them, and the second
supplies the parity hypothesis for the family `swapRep φ₀`.

## `ArthurRowStatement`

Fix a `p`-adic field `F`, an extension `E` and `lift : Option (QuadraticWeilLift F E)`,
with `E = F` when `lift = none`. Let `Y` be a family, indexed by `Fin n`, of A-parameters
`Y j` of the Weil group of `E` of degrees `d j`, with `N = ∑ j, d j > 0`. Assume that each
`Y j` is conjugate-self-dual of some parity `ε_j` for the conjugation data of `lift`
(`HasParity` for `ConjugationData.untwisted` when `lift = none`, for `q.aData` when
`lift = some q`). The parities may differ between members. Let `σ` be a continuous
automorphism of `E` over `F` with `σ * σ = 1`, trivial exactly when `lift = none`, let `ψW`
be a `σ`-invariant additive character of `E`, and let `c` be a full local Langlands
correspondence for `GL` over `E` (`Correspondence.IsFullCorrespondence`). The statement
asserts that `MixedOperators.ArthurRow σ hσ ψW c Y` is nonempty: there are a smooth
representation `rep` of `GL_N(E)` and a linear automorphism `action` of `rep` with

- `action (g · v) = glTwist σ N hσ g · action v`;
- `rep` irreducible of finite length;
- the L-parameter of `rep` under the Artin normalization of `c` is `⊕ Y j`, through the
  L-parameters `associatedArtinRep (Y j)` (`MixedOperators.HasParameter`);
- `action` is Arthur's normalization (`MixedOperators.ArthurNormalized`): `rep` is the
  Langlands quotient of a standard module with irreducible tempered blocks and strictly
  decreasing real exponents, and `action` is induced through the Langlands projection by
  the operator on the standard module that intertwines the pinned twist and fixes a nonzero
  Whittaker functional for the generic character of `ψW`.

This is Arthur's construction of the representation `π_ψ` with its normalized twisted
extension, recalled in AGIKMS §1.4 (Arthur, *The endoscopic classification of
representations*, §2.2). For `GL_N(E)` the representation `π_ψ` is the representation
whose L-parameter is `φ_ψ = ⊕ associatedArtinRep (Y j)`. It exists because `c` is full,
and, as every irreducible representation, it is the Langlands quotient of a standard module
(Langlands classification). Conjugate
self-duality of every `Y j` makes `φ_ψ` conjugate-self-dual, so `π_ψ ∘ θ ≅ π_ψ` for the
pinned twist `θ = glTwist σ N hσ`, and the standard module is `θ`-stable. Its Whittaker
functional for the `σ`-invariant generic character is unique up to scalar and gives the
Whittaker-normalized operator, which preserves the kernel of the Langlands projection and
so induces `action` on `π_ψ`.

The hypothesis is placed on each member because the families used in Proposition 4.5.2
are built from members whose parities are known separately: the members `swapRep (X j)`
and `diagonalA (X k)` keep the parity of `X j` and `X k` (for `q.aData` these are
`Parameter.QuadraticWeilLift.swap_hasParity` and
`Parameter.QuadraticWeilLift.diagonalA_hasParity`), and `swapRep φ₀` has the opposite
parity by `ShapeParityStatement`.

## `ShapeParityStatement`

Let `A` be an A-parameter of the Weil group of `E` of degree `N` with the shape
`φ₀ ⊠ S₂` (`MixedOperators.Shape A`, with `φ₀ = hA.base` irreducible and trivial on the
Arthur `SL₂(ℂ)`, and the trace of `A` the product of the traces of `φ₀` and of the
standard representation of the Arthur `SL₂(ℂ)`). If `A` is conjugate-self-dual of parity
`ε` for the conjugation data of `lift`, the statement asserts that `swapRep φ₀` is
conjugate-self-dual of parity `-ε` for the same data.

The trace identity makes `A` isomorphic to `φ₀ ⊗ S₂`, which is irreducible. Its invariant
pairings are therefore the multiples of one pairing, the tensor product of a pairing on
`φ₀` and the symplectic pairing on `S₂`. The element `d` of the conjugation data has
trivial Arthur component (`QuadraticWeilLift.aData` is `lData.prodTrivial SL₂`, and the
untwisted data has `d = 1`), so the parity of `A` is the parity of `φ₀` times `-1`. The swap
exchanges the two `SL₂(ℂ)` factors and keeps the parity.
