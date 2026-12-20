# The inductive case (b) of the scalar equation (⋆)

Module `Langlands.Endoscopy.CoTempered.JacquetCaseB`.

Source: Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), §7.5 "The inductive case (b)" (pp. 131–132),
with Lemma 7.2.3 (p. 125), Lemma 7.1.2, Lemma 7.1.3, Lemma C.2.3, Theorems C.4.3 and C.4.4 (1)
and Corollary C.5.2.

The scalar equation (⋆) of Corollary 6.5.2 for a datum `X.D : StarData` is
`X.D.Equation` (module `StarEquation`): the quotient
`γ_A(s, ᶜψ_GL ⊗ ψ₀, ψ_E) / γ_A(s, ᶜψ_GL ⊗ φ_{π₀}, ψ_E)` extends holomorphically to `s = 0` with
the prescribed value built from `⟨s_u, π⟩_ψ`. It is proved by induction on `dim ψ₀`
(`X.D.factors.n`). A datum `X : StarCaseData W` adds to `X.D` the multiset `X.φ₀` of blocks
`ρ ⊠ S_d` of the tempered parameter `φ₀` with `ψ₀ = φ̂₀`, the values
`X.p₀ ρ d = ⟨e(ρ, 1, d), π₀⟩_{ψ₀}`, the dimensions `X.dim ρ` and the Weil class `X.block` of
`ψ_GL`. A chain `C : StarChain X.φ₀ X.p₀` records conditions (1)–(3) of Lemma 7.2.3 with bottom
block `ρ₁ ⊠ S_d`, `d = 2x + 1` (`C.ρ`, `C.d`), and `C.CaseB` is condition (4b):
`ρ₁ ⊠ S_{d-2}` occurs in `φ₀` or `d = 2` (`C.lower`),
`⟨e(ρ₁, 1, d), π₀⟩ = -⟨e(ρ₁, 1, d - 2), π₀⟩` (the right side read as `1` at the formal length
zero), and the multiplicity `m = C.m` of `ρ₁ ⊠ S_d` in `φ₀` is odd and greater than one.

In §7.5 the source passes from `π₀ ∈ Π_{ψ₀}` to `π₀' ∈ Π_{ψ₀'}` with
`π₀ ↪ (ρ₁|·|^{-x})^{m-1} ⋊ π₀'`, where `ψ₀' = φ̂₀'`,
`φ₀' = φ₀ - (ρ₁ ⊠ S_{2x+1})^{⊕ m-1} ⊕ (ρ₁ ⊠ S_{2x-1})^{⊕ m-1}`, and
`⟨·, π₀'⟩_{ψ₀'} = ⟨·, π₀⟩_{ψ₀}`. The two structures below collect, as explicit fields, the
objects and relations of §7.5 relating `X` to the smaller datum `Y`. The removal concerns
`m - 1` copies; one copy of `ρ₁ ⊠ S_d` stays in `φ₀'` (`JacquetBlocks.residualB`).

## `JacquetDataB X Y C`

Fields, with their source:

- `n'`, `ψ₀'`, `φπ₀'` and `factors`: `Y.D.factors` is `X.D.factors` with `ψ₀`, its dimension and
  `φ_{π₀}` replaced by `ψ₀'`, `n'` and `φ_{π₀'}`; the field `F`, the extension `E`, the
  quadratic lift, the additive character, the measure and the GL factor `ψ_GL` are shared.
  `dim_eq : Y.dim = X.dim` and `block : Y.block = X.block` say the same of the Weil-class data.
  `dim_pos : 0 < X.dim C.ρ` is the positivity of `dim ρ₁`.
- `K`, `Pup`, `Plow`, `Q` with `split`, `split'`, `splitP`, `splitL` (relation `IsBlockSum` of
  `Parameter.BlockSum`, "`≅ ⊕`"): the parameters entering the gamma comparison on p. 132.
  `split : φ_{ψ₀} ≅ K ⊕ Pup` and `split' : φ_{ψ₀'} ≅ K ⊕ Plow` describe the L-parameters
  `associatedArtinRep ψ₀` and `associatedArtinRep ψ₀'` with a common part `K`, where `Pup` and
  `Plow` stand for the L-parameters of `(ρ₁ ⊠ S₁ ⊠ S_{2x+1})^{⊕ m-1}` and
  `(ρ₁ ⊠ S₁ ⊠ S_{2x-1})^{⊕ m-1}`. `splitP : Pup ≅ Plow ⊕ Q` with
  `Q = (ρ₁(|·|^x ⊕ |·|^{-x}) ⊠ S₁)^{⊕ m-1}` is the restriction of `S_{2x+1}` to the diagonal
  torus. `splitL : φ_{π₀} ≅ φ_{π₀'} ⊕ Q` is Corollary C.5.2 as displayed on p. 132.
- `S`, `criterion`, `prev`, `oddRule`: a system of tempered representations with derivatives
  (`DerivativeSystem`, module `NeighborSign`) satisfying the vanishing criterion of
  Theorem C.4.3 (`S.Criterion`), and the derivative `prev ρ d = D^{(m-1)}_{ρ|·|^x}` with the
  conclusion of Theorem C.4.4 (1) (`S.OddRule prev`, module `JacquetTransport`).
- `σ₀`, `σ₀'` with `param₀`, `param₀'`: the Aubert duals `π̂₀ ∈ Π_{φ₀}` and
  `π̂₀' ∈ Π_{φ₀'}` (here `Y.φ₀` is the multiset of blocks of `φ₀'`).
- `pairing₀`, `pairing₀'`: Lemma 7.1.2 for `ψ₀` and for `ψ₀'`, in the form
  `p₀ c e = S.cotValue σ c e` on the blocks.
- `residual : prev C.ρ C.d σ₀ = some σ₀'`: the embedding `π₀ ↪ (ρ₁|·|^{-x})^{m-1} ⋊ π₀'` read
  on Aubert duals by Lemma C.2.3.
- `type`: `s_u` is trivial for `X` exactly when it is trivial for `Y` (the GL block has the
  other type than `φ₀` on both sides at once).
- `sign`: when `s_u` is nontrivial, the data `JacquetSignB` below.
- `residualValue : Y.D.residualValue = X.D.residualValue`: `π` and `π'` have the same tempered
  part `τ` of their Langlands data, so the values `⟨s_u, τ⟩` agree.

## `JacquetSignB S prev X Y C`

The data of Lemma 7.1.3 (structure `Setting`, module `NeighborSign`) on both sides, used when
`φ_GL = ρ_GL ⊠ S_{2α+1}` has the type of `φ₀`: settings `TX`, `TY` for `I_P(π_GL ⊠ π₀)` and
`I_{P'}(π_GL ⊠ π₀')` with the hypotheses `Setting.Inputs`, built on `X.φ₀`, `X.p₀` and `Y.φ₀`,
`Y.p₀` respectively, with the same class `ρ_GL = X.block` and length `2α + 1 = X.D.b`;
highly non-tempered summands `πX`, `πY` whose values at `e(ρ_GL, 1, 2α + 1)` are the ambient
values `⟨s_u, π⟩_ψ` of `X` and `⟨s_u, π'⟩_{ψ'}` of `Y` (`valueX`, `valueY`); and `ambient`:
when `2α + 1` is odd and `ρ_GL` does not occur in `φ₀`, the embedding
`π ↪ (ρ₁|·|^{-x})^{m-1} ⋊ π'` of the source, read on Aubert duals by Lemma C.2.3 as
`prev C.ρ C.d π̂ = some π̂'`.

## `JacquetCaseBStatement`

`JacquetCaseBStatement.{u,g,r,i,o,w,v,s}` is the proposition: assuming
`Parameter.SumGammaStatement.{u,u}` (module `Parameter.SumGamma`: the monodromy factor and
`normalizedGamma` of a parameter conjugate to a block-diagonal sum are the products of those of
the summands), for every type `W` with decidable equality, all `X Y : StarCaseData W`, every chain
`C : StarChain X.φ₀ X.p₀` with `C.CaseB`, and every `JacquetDataB X Y C`,

- `Y.D.factors.n < X.D.factors.n` (the induction measure `dim ψ₀` decreases), and
- `Y.D.Equation → X.D.Equation` ((⋆) for the smaller datum implies (⋆) for the larger one).

This is the implication of §7.5, made conditional on the multiplicativity of gamma factors
used on p. 132 and on the explicit inputs listed above. The file states the proposition and
does not prove it.
