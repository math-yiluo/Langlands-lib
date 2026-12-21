# The ordinary Aubert image of a mixed Arthur row on `GL_N(E)`

This module states the representation-theoretic identity on `GL_N(E)` that turns the
existence of a terminal sign for the actual Aubert complex into a statement about
ordinary representations. It also derives that existence from the statement.

## The statement

`MixedOrdinarySwapStatement.{u,t,l}` quantifies over the following data:

- a `p`-adic field `F` and an extension `E`;
- a family `X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)` with an index `k`, where
  every block `X j` with `j ≠ k` is tempered (`TemperedA`), the block `X k` has the shape
  `MixedOperators.Shape (X k)` (its trace is that of `φ₀ ⊠ S₂` with `φ₀` irreducible
  tempered), and every `d j` is positive;
- the data `σ`, `hσ`, `ψW` of the pinned twist;
- a full correspondence `c` (`Correspondence.IsFullCorrespondence`);
- Arthur rows `src` of `X` and `tgt` of the swapped family `fun j => swapRep (X j)`
  (`MixedOperators.ArthurRow`).

For all of these it asserts `src.OrdinarySwap tgt`. Write `N = ∑ j, d j`, `x` for the
class of `src.rep` and `y` for the class of `tgt.rep` in the finite-length Grothendieck
group of `GL_N(E)`. Then `src.OrdinarySwap tgt` says that
`Aubert.alternatingOperator` maps `x` to `y` or to `-y`.

In the notation of AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*, arXiv
2410.13504), `ψ = ⊕ X j` is an A-parameter of `GL_N(E)` of Arthur type. The
representation `src.rep` is `π_ψ`, the representation whose L-parameter under `c` is the
L-parameter `φ_ψ` attached to `ψ` (the field `parameter` of the row). The representation
`tgt.rep` is `π_ψ̂` for the parameter `ψ̂` with the two `SL₂(ℂ)` factors exchanged. The
statement is the identity `D(π_ψ) = ±π_ψ̂` for the Aubert involution `D` of `GL_N(E)`.
AGIKMS use this identity (§4.5, proof of Proposition 4.5.2) in the form
`D(π_ψ ⊠ θ_A) = β(ψ) π_ψ̂ ⊠ θ_A`. Here only its ordinary part is stated, with no twist
and no prescribed sign.

### Mathematical source

For a family of this shape, `π_ψ` is the irreducible unitary product
`×_{j ≠ k} π_{X j} × u(δ, 2)`. Here `u(δ, 2)` is the Speh representation of the
discrete series `δ` attached to `φ₀`, and the product is irreducible by Bernstein's
theorem on unitary products. The Aubert involution commutes with parabolic induction
in the Grothendieck group (Aubert 1995, Théorème 1.7(2)). It sends a discrete series
`δ(ρ, a)` to the Zelevinsky segment representation `Z(ρ, a)` and `u(δ(ρ, a), 2)` to
`u(δ(ρ, 2), a)`, up to sign (Mœglin–Waldspurger, *Sur l'involution de Zelevinski*, 1986).
The resulting product is the unitary representation `π_ψ̂`. Identifying it with
`tgt.rep` uses the compatibility of the correspondence `c` with the Langlands
classification. This module does not prove the statement.

The statement uses only the representations of the two rows. The operators
`src.action` and `tgt.action`, the twist `σ` and the character `ψW` take part only
because `ArthurRow` contains them. Parity hypotheses do not enter.

## The consequence

`MixedOperators.ArthurRow.exists_terminalSign` takes the statement `h`, the hypotheses
on `X`, the full correspondence, the continuity of `σ` and two rows `src`, `tgt`. It
returns `β ≠ 0` with
`TerminalSign (sourceComplex σ hσ hcont src.rep src.finite src.action src.twists) tgt.rep tgt.action β`.
The proof applies `src.ordinarySwap_iff tgt hcont` from the module
`Langlands.Endoscopy.CoTempered.MixedArthurImage` to the instance of the statement.
`MixedOperatorsGLStatement` (module `Langlands.Endoscopy.CoTempered.MixedOperators`)
takes such a terminal sign as its hypothesis.
