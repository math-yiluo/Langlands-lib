# The parity of the base of a block of shape `φ₀ ⊠ S₂`: proof

`Langlands.Endoscopy.CoTempered.shapeParity` proves
`Langlands.Endoscopy.CoTempered.ShapeParityStatement` (module
`Langlands.Endoscopy.CoTempered.MixedRows`). Let `A` be an A-parameter of the Weil group
of `E` with the shape `φ₀ ⊠ S₂` (`MixedOperators.Shape A`, `φ₀ = hA.base`), and
conjugate-self-dual of parity `ε` for the conjugation data `D` of `lift`
(`ConjugationData.untwisted` for `lift = none`, `q.aData` for `lift = some q`). Then
`swapRep φ₀` is conjugate-self-dual of parity `-ε` for `D`.

The argument is the one outlined in `MixedRows.md`: `A` is equivalent to `φ₀ ⊗ S₂`,
which is irreducible, and the sign of `S₂` is `-1`. The equivalence is obtained from
equality of characters against an irreducible representation, so no complete
reducibility of `A` is used.

## The general statement

The work is done by `ShapeParity.hasParity_base`, for an arbitrary group `H` and the
product `Γ = H × SL₂(ℂ)`, whose last factor plays the role of the Arthur `SL₂(ℂ)`. The
conjugation data `D` of `Γ` are assumed to act only on `H`:
`D.c g = ((D.c (g.1, 1)).1, g.2)` and `D.d.2 = 1`. The inputs are

- `ρ : Γ →* GL_e(ℂ)` with `e > 0`, trivial on `1 × SL₂(ℂ)`, whose only subspaces of
  `ℂ^e` stable under all `ρ g` are `⊥` and `⊤`;
- `σ : Γ →* GL_2(ℂ)` with `σ g = g.2` as a matrix;
- `A : Γ →* GL_N(ℂ)` with `tr A(g) = tr ρ(g) · tr σ(g)` for every `g`, and
  `HasParity D A ε`.

The conclusion is `HasParity D ρ (-ε)`.

### Step 1: `ρ` is irreducible and has a parity

`ShapeParity.isIrreducible_of_submodule` turns the condition on stable subspaces into
irreducibility of `matrixObject ρ` (the subrepresentations of `matrixAction ρ` are the
stable subspaces, and `ℂ^e ≠ 0` because `e > 0`). Since `ρ (1, a) = 1`, `ρ g = ρ (g.1, 1)`.

The pairing of `HasParity D A ε` makes `A` conjugate-self-dual
(`conjugateDualityPairing`): there is an invertible `P` with
`P A(g) = (A(c g)⁻¹)ᵀ P`. Conjugation invariance of the trace (`trace_units_conj'`) and
`tr Xᵀ = tr X` give `tr A(g) = tr A((c g)⁻¹)`. At `g = (h, 1)` both sides are
`2 · tr ρ(·)`, because `tr σ (h', 1) = tr 1 = 2` and, by the hypothesis on `D`,
`(c (h, 1))⁻¹` has last coordinate `1`. Dividing by `2`, and using that `ρ` only depends
on the first coordinate and `((c g)⁻¹).1 = ((c (g.1, 1)).1)⁻¹`, gives
`tr ρ(g) = tr ρ((c g)⁻¹)` for all `g`.

`ShapeParity.conjugateDual D ρ` is the matrix representation `g ↦ (ρ(c g)⁻¹)ᵀ`; its
trace is `tr ρ((c g)⁻¹)`. So `ρ` and its conjugate dual have the same character
(`ShapeParity.character_matrixObject` identifies the character of `matrixObject` with
the matrix trace) and the same degree. The trace comparison with an irreducible
representation, `FiniteRepresentation.irreducibleCharacterComparison`, gives a linear
equivalence intertwining them. `ShapeParity.exists_hasParity` turns its matrix `P` into
the Gram matrix of an invariant pairing: `P ρ(g) = (ρ(c g)⁻¹)ᵀ P` is equivalent to
`ρ(c g)ᵀ P ρ(g) = P`. Then `invariantGramParity` (Schur's lemma for the irreducible `ρ`)
provides a sign `ε₀` with `HasParity D ρ ε₀`.

### Step 2: the parity of `T = ρ ⊗ σ`

The standard representation `σ` has parity `-1`: the form
`planeAlternatingForm x y = x₀ y₁ - x₁ y₀` is nondegenerate, is multiplied by
`det g.2 = 1` under `σ`, `σ (c g) = σ g` because `D.c` does not change the last
coordinate, `σ (D.d) = 1` because `D.d.2 = 1`, and the form is alternating. Let
`T = tensorGL.comp (ρ.prod σ)` be the Kronecker product (degree `e * 2`). By
`HasParity.tensor` (with `parityMatrix`), `HasParity D T (ε₀ · (-1))`.

### Step 3: `T` is irreducible

The matrices of `T` span all matrices of size `e * 2`:

- the matrices of `ρ` span all `e × e` matrices, by Burnside's theorem for the
  irreducible `ρ` (`Langlands.LinearAlgebra.matrix_span_eq_top_of_irreducible`);
- the matrices of `SL₂(ℂ)` span all `2 × 2` matrices (`ShapeParity.span_SL₂`): with
  `U = [[1,1],[0,1]]`, `L = [[1,0],[1,1]]` and `t = diag(2, 1/2)` one has
  `E₀₁ = U - 1`, `E₁₀ = L - 1`, `E₀₀ = (2/3)(t - 1/2)` and `E₁₁ = 1 - E₀₀`;
- Kronecker products of spanning families span (`ShapeParity.span_tensorMatrix`), by
  `Submodule.map₂_span_span` for the bilinear map `ShapeParity.tensorBilin` and because
  the Kronecker product of two matrix units is a matrix unit
  (`ShapeParity.tensorMatrix_single`).

Every product `ρ(g) ⊗ a` with `g ∈ Γ`, `a ∈ SL₂(ℂ)` is the matrix `T(g.1, a)`, since
`ρ(g.1, a) = ρ(g)`. `ShapeParity.isIrreducible_of_span` then shows that `T` is
irreducible: the matrices preserving a stable subspace `U` form a subspace containing
all `T(g)`, hence all matrices, and a nonzero vector of `U` is sent to any given vector
by a suitable matrix.

### Step 4: comparison with `A`

At `g = 1` the trace identity gives `N = e · 2`. By `ShapeParity.trace_tensorMatrix`
(`tr (X ⊗ Y) = tr X · tr Y`) and the trace identity, `T` and `A` have the same
character. As `T` is irreducible, `irreducibleCharacterComparison` gives an equivalence
from `matrixObject T` to `matrixObject A`, and `HasParity.pull` transports the parity:
`HasParity D T ε`. Since `T` is irreducible its parity is unique (`HasParity.unique`),
so `ε₀ · (-1) = ε`, that is `ε₀ = -ε`, and `HasParity D ρ (-ε)`.

## The target statement

`shapeParity` splits on `lift` and applies `ShapeParity.hasParity_base` with
`H = LSource nonarchimedean (weilSubgroup F E)` (the Weil–Deligne factor `W_E × SL₂(ℂ)`),
`ρ = hA.base`, `σ = (Index.planeRep (weilSubgroup F E) true).val` (the standard
representation of the Arthur factor) and the given `A`. The fields `pos`, `tempered`,
`irreducible` and `trace` of `MixedOperators.Shape` are exactly the hypotheses on `ρ`,
and both conjugation data satisfy the hypotheses on `D` definitionally:
`ConjugationData.untwisted` has `c = 1`, `d = 1`, and `QuadraticWeilLift.aData` is
`lData.prodTrivial SL₂`.

This gives the parity `-ε` of `φ₀`. The swap `swapRep φ₀` exchanges the Deligne and the
Arthur factors. Neither conjugation data moves these factors and both have
`d = ((d_W, 1), 1)`, so the same pairing has the same parity for `swapRep φ₀`. For
`q.aData` this is `Parameter.QuadraticWeilLift.swap_hasParity`; for the untwisted data
the proof repeats its argument, evaluating the invariance of the pairing at
`((w, a), d)`.

The Lean proof depends only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.
