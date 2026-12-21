# Tensor presentations for the smaller data of case (c)

`Langlands.Endoscopy.CoTempered.MixedModelsStatement` produces the structure
`MixedGamma.Models c.X C D'` of `Langlands.Endoscopy.CoTempered.MixedExpansion` for the smaller
data `D'` of a one-block induction in case (c) of Lemma 7.2.3. Through
`MixedExpansionStatement` this gives the multiplicative expansion `MixedGamma.Expansion` of
case (c). The file states the result and does not prove it.

## Source

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets* (arXiv:2410.13504), §7.6, case (c). With `d = 2x+1` and `t = 2y+1` the smaller
parameters are

- `φ_{σ₀'} = φ₀ - ρ₁ ⊠ (S_d^{⊕ m-1} ⊕ S_t) ⊕ ρ₁ ⊠ S_{d-2}^{⊕ m-2}`, whose blocks are
  `MixedGamma.base C`;
- `ψ̂₀' = φ_{σ₀'} ⊕ ρ₁ ⊠ S_{d-1} ⊠ S₂`, and its dual `ψ₀'`, which has the tempered blocks of
  `φ_{σ₀'}` in the Arthur variable and the mixed block `ρ₁ ⊠ S₂ ⊠ S_{d-1}`;
- `ψ' = ψ_GL ⊕ ψ₀' ⊕ ᶜψ_GL^∨`, used in Lemma 7.6.2 through Corollary 4.5.3.

The proof of Lemma 7.6.2 compares the normalized intertwining operators of `ψ` and `ψ'` by
gamma factors. `MixedGamma.Models` collects the tensor presentations that those gamma factors
are computed from: the original data presented by `JacquetGamma.Family`, the smaller
parameters `ψ₀'` and `φ_{π₀'}`, and a model `A` of the mixed block on the hatted side.

## The statement

The statement takes four results as premises: `SimConjCancelStatement` (cancelling a common
block under simultaneous conjugacy), `DirectSumLStatement`, `StarShapeStatement` and
`MixedStandardStatement`. Its data and hypotheses are:

- a case `c : StarPacketCase`, a chain `C` in case (c) (`C.CaseC`), and a one-block induction
  `I : MixedMember.Input c C p N d` with the binders of `MixedMemberStatement`;
- a `StarData` `D'` with `D'.factors = I.factors`, the factors of `c.X.D` with the degree
  `p.residual.G.degree`, `ψ₀ := I.ψ` and `φ_{π₀} := I.φ`;
- `B.Presents c.pres.residual`, Weil models `I.ρ` of dimensions `I.dim = c.X.dim`, trivial on
  `SL₂`, whose traces on the Weil group agree with those of the blocks of the good-parity
  realization `c.blocks` (the hypotheses of `StarShapeStatement`);
- `JacquetGamma.Infinitesimal c.X.D.factors`: the infinitesimal parameters of `ψ₀` and
  `φ_{π₀}` are conjugate;
- a Weil model `τ` of the GL block, trivial on `SL₂`, with the shape `InitialGLShape` of the
  conjugate GL parameter;
- the line data `JacquetGamma.Line H c.X.block C.ρ` for every `JacquetGamma.Family H` on
  `(c.X.φ₀, extendC C I.Δ)` whose GL model is `τ` and whose Weil models are `I.ρ`;
- a block-diagonal Arthur presentation of `I.ψ`: up to conjugation, `I.ψ` is the
  block-diagonal sum of `arthurBlock (I.ρ (b j)) (a j) (e j)`. Here `arthurBlock τ a e` is
  `τ ⊠ S_a ⊠ S_e`, with Deligne length `a` and Arthur length `e`. The triples
  `(b j, a j, e j)` are the blocks `(ρ, 1, l)` for `(ρ, l)` in `base C` with `l > 0`, together
  with `(ρ₁, 2, d-1)`;
- an A-parameter `A` simultaneously conjugate to `arthurBlock (I.ρ ρ₁) (d-1) 2`, the mixed
  block `ρ₁ ⊠ S_{d-1} ⊠ S₂` of `ψ̂₀'`.

The conclusion is a `MixedGamma.Models c.X C D'` whose ordinary blocks are `I.Δ` and whose
mixed block is `A`.

No parity of the blocks is assumed. The statement therefore applies whether or not the GL
block has the same type as the original blocks.

## Mathematical content

The fields of `MixedGamma.Models` are obtained as follows.

- `source` is the family with GL model `τ` and Weil models `I.ρ`. Its field `arthur`, the
  presentation of the associated L-parameter of `ψ₀` on `initialStrings c.X.φ₀`, is the
  conclusion of `StarShapeStatement` for the realization `c.blocks`. Its field `standard`,
  the presentation of `φ_{π₀}` on `extendC C I.Δ`, is the last conjunct of
  `MixedStandardStatement` applied to the packing `I.pack` and the coordinates `I.coord`.
  Its field `infinitesimal` is the hypothesis on `c.X.D.factors`. The field `line` is the
  hypothesis on families.
- `n'`, `ψ₀'` and `φπ₀'` are `p.residual.G.degree`, `I.ψ` and `I.φ`, and `factors` is
  `D'.factors = I.factors`.
- `standard` is the field `shape` of `I.coord`.
- `arthur`: the associated L-parameter of `τ ⊠ S_a ⊠ S_e` is
  `⊕_{i<e} τ |·|^{(e-1-2i)/2} ⊠ S_a`. For the blocks `(ρ, 1, l)` these are the entries of
  `initialStrings (base C)`. For `(ρ₁, 2, d-1)` they are `mixedStrings ρ₁ (d-1)`. Blocks of
  length zero in `base C` (the blocks `ρ₁ ⊠ S_{d-2}` when `d = 2`) contribute nothing.
- `diagonal`: restricting `A` diagonally sends `ρ₁ ⊠ S_{d-1} ⊠ S₂` to
  `ρ₁ ⊠ (S_{d-1} ⊗ S₂) = ρ₁ ⊠ (S_d ⊕ S_{d-2})` (Clebsch–Gordan). After the swap this becomes
  `ρ₁ ⊠ S₁ ⊠ (S_d ⊕ S_{d-2})`, whose associated L-parameter is
  `initialStrings {(ρ₁, d), (ρ₁, d-2)}`.
- `swap`: `swapRep A` is `ρ₁ ⊠ S₂ ⊠ S_{d-1}`, whose associated L-parameter is
  `mixedStrings ρ₁ (d-1)`.
- `infinitesimal` is deduced from the infinitesimal conjugacy of the original data. For a
  multiset `Γ` of twisted blocks `(b, c, l)` (class, doubled twist, Deligne length), the
  infinitesimal parameter of the parameter presented on `Γ` is presented by the twisted
  characters `inf Γ = Σ_{(b,c,l) ∈ Γ} {(b, c + l - 1 - 2i) : i < l}`. Write
  `S_l = {l-1, l-3, …, 1-l}` for the exponents on the line `ρ₁`, and `k = (t-d)/2`. Since
  `c.X.φ₀ = base C + (m-1)·(ρ₁, d) + (ρ₁, t) - (m-2)·(ρ₁, d-2)`, the exponents of
  `inf (initialStrings c.X.φ₀)` on the line `ρ₁` exceed those of
  `inf (initialStrings (base C))` by `(m-1) S_d + S_t - (m-2) S_{d-2}`. The other summands
  of the identity give:
  - `inf (mixedStrings ρ₁ (d-1))` is `S_d + S_{d-2}`;
  - the added blocks `extendC C Δ - Δ = (m-2)·twists ρ₁ (d-1) 1 + twists ρ₁ (d-1+k) (k+1)`
    contribute `(m-2)·{d-1, 1-d} + {t-1, t-3, …, d-1} + {1-d, …, 1-t}`.

  Because `S_d = S_{d-2} + {d-1, 1-d}` and `S_t = S_{d-2} + {t-1, …, d-1} + {1-d, …, 1-t}`,
  this gives
  `inf (initialStrings c.X.φ₀) = inf (initialStrings (base C)) + inf (mixedStrings ρ₁ (d-1)) + inf (extendC C Δ - Δ)`.
  By `Presents.blockSum` of `Langlands.Endoscopy.Parameter.BlockConjugacy`, the infinitesimal
  parameters of `ψ₀` and `φ_{π₀}` are then simultaneously conjugate to the block sums of
  those of `ψ₀'` and `φ_{π₀'}` with one common block, the infinitesimal parameter of the
  added blocks. Conjugacy for the original data and `SimConjCancelStatement` give
  conjugacy for the smaller data.

The infinitesimal conjugacy for the smaller data is therefore not a hypothesis: it is derived
from that of the original data through the multiset identity above. This derivation needs
the cancellation of a common block, which is why `SimConjCancelStatement` is a premise.
