# The operators of the mixed comparison on `GL_N(E)` from their inputs

The module `Langlands.Endoscopy.CoTempered.MixedAssembly` states
`MixedOperatorsAssemblyStatement`: the implication

```
MixedSignedStatement → MixedNormalizedStatement → MixedNormalizedSingleStatement →
  ArthurRowStatement → ShapeParityStatement → MixedOperatorsGLStatement
```

with the same universe parameters `u, t, l` throughout (`ShapeParityStatement` has only `u`).
The file states the implication and does not prove it.

## Source

AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv 2410.13504), Proposition 4.5.2, proof of
the inductive step, and Corollary 4.5.3. `MixedOperatorsGLStatement` (module
`MixedOperators`) asks, for a family `X` with the block `X k = φ₀ ⊠ S₂` and the other blocks
tempered, and the representations `π_ψ` (`src`) and `π_ψ̂` (`tgt`) with Arthur's action whose
Aubert complex has terminal sign `β`, for operators `MixedSign.Operators` of the diagonal
transition with twist `σ` and quotient `(π_ψ̂, θ_A)`. In the proof of Proposition 4.5.2
these operators live on a nonsplit extension

```
0 → π_{ψ̂'} × π_{ψ₀ᴬ} → π_{ψ̂'} × Î_{ψ₀} → π_ψ̂ → 0,
```

where `ψ̂'` is the swapped family without the block `k`, `ψ₀ᴬ = diagonalA (X k)`, and
`Î_{ψ₀}` is the normalized induction of `π̂_{φ₀}|det|^{-1/2} ⊠ π̂_{φ₀}|det|^{1/2}`. The
comparison (`MixedTransition.Comparison`) has two halves, which
`MixedOperators.assemble` puts together:

- the signed half (`MixedOperators.Signed`): the twisted operator on the extension acts on
  the subrepresentation by the sign `MixedCross.sign lift X` times Arthur's action and
  induces `β` times Arthur's action on the quotient; `MixedSignedStatement` supplies the
  extension with this half, for one block (`MixedSignedSingleStatement`) and for a family
  with further blocks (`MixedSignedFamilyStatement`, which also gives the inclusion as an
  isomorphism `sub ≅ hat × low` followed by an induced map);
- the normalized half (`MixedOperators.Normalized`): the normalized holomorphic families on
  the middle term and on the subrepresentation, with normalizing factors
  `MixedSign.normalizer` at `swapRep (X k)` and at `diagonalA (X k)`;
  `MixedNormalizedStatement` and `MixedNormalizedSingleStatement` supply it on every
  extension of the given shape.

Both inputs take as hypotheses the representations with Arthur's action of the families
`Function.update (fun j => swapRep (X j)) k (diagonalA (X k))` (`π_{ψ̂'} × π_{ψ₀ᴬ}`),
`fun j => swapRep (X (k.succAbove j))` (`π_{ψ̂'}`), `fun _ => diagonalA (X k)` (`π_{ψ₀ᴬ}`) and
`fun _ => swapRep φ₀` (`π̂_{φ₀}`), which `MixedOperatorsGLStatement` does not provide.
`ArthurRowStatement` (module `MixedRows`) gives them from the parity of each member;
`ShapeParityStatement` gives the parity `-ε` of `swapRep φ₀`, the other members keeping the
parity `ε` of `X`.

## Provenance

The statement is derived: it records that the GL statement of Proposition 4.5.2 and
Corollary 4.5.3 is the combination of the statements named above, as in the proof of
Proposition 4.5.2, where the twisted operator on `π_{ψ̂'} × Î_{ψ₀}` is both normalized
(a composition of normalized intertwining operators) and signed (it acts on the
subrepresentation and on the quotient through Arthur's actions).
