# Reduction of MW §I.4 (i) to the simplicity of its poles

Module `Langlands.Representation.NormalizedIntertwining.DiscretePairPoleReduction`. It
concerns Lemma I.4 (i) of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS
(4) 22 (1989) (`moeglin-waldspurger-1989-residual-spectrum`, printed pp. 611–612; PDF page =
printed page − 603), in the \(p\)-adic case, stated in the module `DiscretePairPoles` as
`DiscretePairPoleStatement`. The file states two propositions and contains no proof:
the simplicity of the poles on its own, and the implication that derives the whole lemma
from it and from three other statements of MW §I.1–§I.2.

Let `F` be a \(p\)-adic field with its canonical topology, `ψ` a unitary additive character
of `F` and `ν` a Haar measure on `F` self-dual for `ψ`. All representations are smooth and
complex, with values in `SmoothRep.{0, uF, max uF uV}`. Write `π[x]` for the twist of `π` by
`|det|^x`, `×` for normalized parabolic induction and `q` for the residue cardinality of `F`.

## Common data

The data are those of `DiscretePairPoleStatement`, with the same binders in the same order:

- `n, n' > 0` and blocks `π = (δ, δ')` on the shape `Shahidi.twoBlocks n n'`, with `δ` and
  `δ'` irreducible, unitarizable and square-integrable;
- the parameters `(ρ, t)` and `(ρ', t')` of `δ` and `δ'` (MW §I.3, printed p. 610), given as
  segments `Δ`, `Δ'` of degrees `n`, `n'` with `IsSegmentHead Δ δ` and `IsSegmentHead Δ' δ'`,
  and unitarizable supercuspidal representations `ρ`, `ρ'` representing their midpoints;
  `t = (Δ.length − 1)/2` and `t' = (Δ'.length − 1)/2`;
- `σ = Equiv.swap 0 1`, a point `s ∈ ℂ²` and `s₀ = s_0 − s_1`;
- the pole condition `P(s)`: (a) `ρ ⊗ |det|^{i Im s₀} ≅ ρ'` and (b) `Re s₀ − (t + t') ∈ ℤ`
  and `−(1 + t + t') ≤ Re s₀ < −|t − t'|`.

## `DiscretePairSimplePoleStatement`

If `P(s)` holds, there are a presentation `P₀` of `N(σ, π, ·)`
(`IsNormalizedPresentation`) and a rational family `Q` from `I(π, s')` to `I(σπ, σs')`,
regular at `s`, such that for all `s' ∈ ℂ²`
`P₀.den(χ_{s'}) · Q.num(s') = Q.den(χ_{s'}) · (1 − q^{s₀ − s'₀}) · P₀.num(s')`, where
`s'₀ = s'_0 − s'_1` and `q^{−x}` is `RankinSelberg.spectralPoint q x`.

This is word for word the second half of clause (2) of `DiscretePairPoleStatement`: the family
`s' ↦ (1 − q^{s₀ − s'₀}) N(σ, π, s')` is holomorphic at `s`, so a pole of `N(σ, π, ·)` at `s`
has order at most one. It is the sentence "ces pôles sont simples" that closes part (i) of MW's
lemma (printed p. 611). MW prove it on printed p. 612, from the sentence "Il reste à montrer
que les pôles sont simples" on. After a unitary twist they take `ρ = ρ'`, real
`s₀` and `t ≥ t'`, and embed `δ'` into `ρ[t'] × ⋯ × ρ[−t']`. Then `N(σ, δ ⊗ δ', ·)` is
compared with a product of the operators `N(σ, δ ⊗ ρ[j], ·)`, `t' ≥ j ≥ −t'`, each of which
has its only real pole at `s₀ = j − t − 1`; these poles are distinct, so it suffices that
each of them is simple. By the normalizing factor (1) of §I.4 it then suffices that the
unnormalized operator `M(σ, δ ⊗ ρ[j], ·)` has no pole at `s₀ = j − t − 1`. Embedding `δ` into
`ρ[t] × ⋯ × ρ[−t]` compares this operator with a product of the operators
`M(σ, ρ[k] ⊗ ρ[j], ·)` between supercuspidal blocks, `−t ≤ k ≤ t`. By a theorem of Olshanskii
(MW's reference [O], Theorem 1(f); in the Math. USSR Sbornik 22 (1974) translation it is in
§2.1, printed pp. 231–232) each of these has its only real pole at `s₀ = j − k`, so their
product has no pole at `s₀ = j − t − 1`.

## `DiscretePairPoleReductionStatement`

The four statements

- `NormalizedCocycleStatement` (module `Cocycle`, MW §I.1 (1)): the normalized operators
  satisfy the cocycle relation `N(σ'σ, π, s) = N(σ', σπ, σs) ∘ N(σ, π, s)`, with
  denominators cleared, for irreducible admissible blocks;
- `TemperedHolomorphyStatement` (module `TemperedHolomorphy`, MW §I.1 (2)): for irreducible
  admissible tempered blocks and `Re(s_i − s_j) ≥ 0` on the inversions of `σ`, `N(σ, π, ·)`
  is holomorphic at `s` and its value there is nonzero;
- `LanglandsQuotientImageStatement` (module `LanglandsQuotientImage`, MW §I.2 (1)): for
  irreducible admissible unitarizable square-integrable blocks and
  `Re s_1 ≥ ⋯ ≥ Re s_r`, the operator of the order-reversing permutation is holomorphic at
  `s` and the image of its value is the irreducible head of `I(δ, s)`;
- `DiscretePairSimplePoleStatement` above

together imply `DiscretePairPoleStatement`. All five are at the universe levels `uF`, `uV`.

This follows MW's proof of (i) (printed pp. 611–612), which locates the poles before proving
that they are simple. MW: a pole has `Re s₀ < 0` by §I.1 (2); for `Re s₀ < 0`, Lemma I.2 (ii)
applied to `σπ` shows that `s` is a pole exactly when `δ[s_0] × δ'[s_1]` is reducible, and
by Zelevinsky's criterion ([Z], Th. 9.7 (a)) this product of the heads of the segments
`Δ[s_0]` and `Δ'[s_1]` is reducible exactly when these segments are linked. For
`Re s₀ < 0` the two segments are linked exactly when `P(s)` holds: condition (a) puts both
segments on one cuspidal line, and then (b) says that their endpoints differ by integers,
that neither segment contains the other, and that their union is again a segment. The
implication below uses, in place of Lemma I.2 (ii), the three statements of §I.1–§I.2
listed above. The case analysis is:

- *`Re s₀ ≥ 0`.* `TemperedHolomorphyStatement`, since square-integrable representations are
  tempered and the only inversion of `σ` is `(0, 1)`. Here `P(s)` fails.
- *`Re s₀ < 0` and `P(s)` fails.* The operator `N(σ, σπ, ·)` is holomorphic at `σs` with a
  nonzero value, by `TemperedHolomorphyStatement`. Its source `δ'[s_1] × δ[s_0]` is
  irreducible, as the two segments are not linked, so this value is injective. By the
  cocycle relation `N(σ, σπ, σ·) ∘ N(σ, π, ·)` is the identity, so `N(σ, π, ·)` is
  holomorphic at `s`.
- *`P(s)` holds.* If `N(σ, π, ·)` were holomorphic at `s`, the cocycle relation would make
  the value of `N(σ, σπ, ·)` at `σs` surjective onto `I(π, s) = δ[s_0] × δ'[s_1]`. By
  `LanglandsQuotientImageStatement`, applied to the blocks `σπ` at `σs` (where
  `Re s_1 > Re s_0`), the image of this value is irreducible. So `δ[s_0] × δ'[s_1]` would be
  irreducible, although the segments are linked. Hence `N(σ, π, ·)` has a pole at `s`, and
  `DiscretePairSimplePoleStatement` gives its simplicity.
