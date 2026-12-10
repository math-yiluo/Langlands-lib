# Steps of the vanishing residue in MW §I.6.2, Lemma (i)

Module `Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueInputs`. It
splits `SpehDiscretePairResidueStatement` (module `SpehDiscretePairInputs`), the second half of
the induction step in the proof of part (i) of the Lemma of §I.6.2 of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989)
(`moeglin-waldspurger-1989-residual-spectrum`, printed pp. 618–621; PDF page = printed
page − 603), into the three steps of MW's argument. The file defines one predicate and states
three propositions; it contains no proof. Together the three propositions imply
`SpehDiscretePairResidueStatement` (see the section on their use below).

Notation and data are those of the Markdown page of `SpehDiscretePairInputs`: `F` is a
\(p\)-adic field, all representations are smooth and complex with values in
`SmoothRep.{0, uF, max uF uV}`, `π[x]` is the twist of `π` by `|det|^x`, `×` is normalized
parabolic induction from the standard upper block parabolic subgroup, `q` is the residue
cardinality of `F` and `q^{−x}` is `RankinSelberg.spectralPoint q x`. The data `δ`, `δ'`, `Δ`,
`Δ'`, `ρ`, `ρ'`, `k`, `J` and the point `s = (c, c')` are those of
`SpehDiscretePairResidueStatement`, with the same binders in the same order:
`IsSegmentHead Δ δ`, `IsSegmentHead Δ' δ'`, `ρ` and `ρ'` represent the midpoints of `Δ` and
`Δ'`, `ℓ = Δ.length = 2t + 1`, `ℓ' = Δ'.length = 2t' + 1`, `J 0` is a Speh block
`J(δ, −k/2, k/2)` (`IsSpehBlock … δ k (J 0)`), `J 1 ≅ δ'` (`IsSpehBlock … δ' 0 (J 1)`), and `s`
satisfies `IsSpehDiscretePairPoint … k s`: `ρ ⊗ |det|^{iy} ≅ ρ'` with `y = Im(c − c')`, and
`Re c + k/2 + |t − t'| = Re c'`. `σ = Equiv.swap 0 1`, and `I(J, s)` is
`induced F.canonicalTopologicalData _ J s`.

## Normalization

Since `Δ.twist t` begins with `ρ`, the segment `Δ` begins with `Δ.base = ρ[−t]`. Put
`γ = c + k/2`. Then `J(δ, −k/2, k/2)[c] = J(δ, −k, 0)[γ]`, and
`δ'[c'] = δ'_ρ[|t − t'|][γ]` with `δ'_ρ = δ'[−iy]`, whose cuspidal support lies on the line of
`ρ` because `ρ' ⊗ |det|^{−iy} ≅ ρ`. So after the twist by `|det|^{−γ}`, `I(J, s)` becomes MW's
`J(δ, −a − 1, 0) × δ''` at the point `0`, with `δ'' = δ'_ρ[|t − t'|]`, `ρ' = ρ` and MW's
`a + 1` equal to `k`. MW's pole condition of step (4) (printed p. 619), `0 ≤ a ≤ t + t' − |t − t'|`,
reads `1 ≤ k ≤ min(ℓ, ℓ')`, since `t + t' − |t − t'| = 2 min(t, t') = min(ℓ, ℓ') − 1`.

## `IsSpehDiscretePairResidueImage`

`IsSpehDiscretePairResidueImage F ψ ν hn δ Δ Δ' a s B K u`, for `a : ℕ`, a block shape `B` of
`N`, blocks `K` on `B` and a parameter `u : Fin B.length → ℂ`, says that `I(K, u)` is MW's
`d × d' × J(δ, −a, 0)` (printed p. 620) twisted by `|det|^γ`, where now `γ = c + (a + 1)/2`
(so `γ = c + k/2` when `k = a + 1`). The pieces, in MW's normalization:

- `d'` is the unique irreducible submodule of `ρ[t' + |t − t'|] × ⋯ × ρ[−t − a − 1]`, the
  essentially square-integrable representation of the union of the segments of `δ[−a − 1]`
  and `δ''`. In the Library it is a segment head (`IsSegmentHead`, an irreducible quotient of
  the increasing product, equivalently the irreducible submodule of the decreasing one) of the
  segment `Δu` beginning at `Δ.base.twist (−(a + 1)) = ρ[−t − a − 1]` with length
  `max(ℓ, ℓ') + a + 1`; its end is `ρ[t' + |t − t'|]`.
- `d` is the unique irreducible submodule of `ρ[t − a − 1] × ⋯ × ρ[−t' + |t − t'|]`, for the
  intersection of the two segments: the segment head of `Δi`, beginning at
  `Δ.base.twist (ℓ ∸ ℓ') = ρ[−t' + |t − t'|]` (`ℓ ∸ ℓ' = max(ℓ − ℓ', 0) = t − t' + |t − t'|`)
  with length `min(ℓ, ℓ') − (a + 1)`; its end is `ρ[t − a − 1]`. When this length is `0`
  (MW's endpoint `a = 2 min(t, t')`) the intersection is empty and `d` is omitted, following
  the convention of MW §I.6.1 (printed p. 615).
- `J(δ, −a, 0) = S[−a/2]` for a Speh block `S` with `IsSpehBlock … δ a S`, i.e.
  `S ≅ J(δ, −a/2, a/2)`.

Precisely, either

- `min(ℓ, ℓ') = a + 1`, `B` has two blocks, `IsSegmentHead Δu (K 0)`,
  `IsSpehBlock … δ a (K 1)` and `u = (γ, γ − a/2)`; or
- `a + 1 < min(ℓ, ℓ')`, `B` has three blocks, `IsSegmentHead Δi (K 0)`,
  `IsSegmentHead Δu (K 1)`, `IsSpehBlock … δ a (K 2)` and `u = (γ, γ, γ − a/2)`.

The block sizes are required to be the degrees of the segments and `(a + 1) n`, and the blocks
are transported along these equalities (`h ▸ K i`), as in `SpehDiscretePairResidueStatement`.
Both alternatives exclude each other and determine `I(K, u)` up to isomorphism, since segment
heads and Speh blocks are determined up to isomorphism by their data.

## `SpehDiscretePairOffPoleHolomorphyStatement`

With the data and hypotheses of `SpehDiscretePairResidueStatement` up to and including
`IsSpehDiscretePairPoint … k s`, if the pole condition `1 ≤ k ≤ min(ℓ, ℓ')` fails, then
`N(σ, J, ·)` is holomorphic at `s` (`IsNormalizedHolomorphicAt`).

Source: MW printed p. 620, first sentence: "Si ces conditions ne sont pas vérifiées, (2), (3)
et (4) impliquent l'holomorphie de A(s), donc celle de N(σ, π_{a+1}, s) d'après le
diagramme (1)". For `k ≥ 1` the pole condition fails exactly when `k > min(ℓ, ℓ')`, and then
in the factorization `i ∘ N(σ, π_{a+1}, s) ∘ p = D(s) ∘ C(s) ∘ B(s)` of MW's diagram (1) the
operators `B` (MW §I.1 (2)), `C` (the induction hypothesis `SpehDiscretePairHolomorphicBelow`)
and `D` (MW Lemma I.4, no pole when `a > t + t' − |t − t'|`) are holomorphic at `0`. For
`k = 0`, the start of MW's induction, `J ≅ (δ, δ')` and `Re(c − c') = −|t − t'|`, where the
segments of `δ[c]` and `δ'[c']` are not linked, and MW Lemma I.4 gives holomorphy.

## `SpehDiscretePairResidueImageStatement`

With the data and hypotheses of `SpehDiscretePairResidueStatement`, let `k = a + 1` with
`a + 1 ≤ min(ℓ, ℓ')` (the pole condition), and let `P₀` be a presentation of `N(σ, J, ·)`
(`IsNormalizedPresentation`) and `Q` a rational family regular at `s` with
`P₀.den · Q.num = Q.den · (1 − q^{s₀ − s'₀}) · P₀.num` (`s₀ = c − c'`, `s'₀ = s'_0 − s'_1`), so
that `Q(s)` is `log q` times the residue of `N(σ, J, ·)` at `s` along the hyperplane
`s'₀ = s₀`. Then there are a block shape `B`, blocks `K` and a parameter `u` with
`IsSpehDiscretePairResidueImage … a s B K u`, a smooth representation `X` of
`GL_{(k + 1) n + n'}(F)`, and intertwining maps `ι : I(σJ, σs) → X` (injective),
`j : I(K, u) → X` and `g : I(J, s) → I(K, u)` with `ι ∘ Q(s) = j ∘ g`.

Source: MW printed p. 620. With `N` the residue of `N(σ, π_{a+1}, ·)` at `0` and
`D = lim s₀ D(s)`, MW's diagram (1) gives `i ∘ N ∘ p = D ∘ C(0) ∘ B(0)`, where
`p : δ × J(δ, −a, −1) × δ[−a − 1] → J(δ, −a − 1, 0)` is surjective and
`i : J(δ, −a − 1, 0) → δ[−a − 1] × J(δ, −a, −1) × δ` is injective, both independent of `s`.
By MW Lemma I.6.1 (printed pp. 615–616) the residue of `N(σ, δ[−a − 1] ⊗ δ'', ·)` has image
`d × d'`, and by step (3) the image of `C(0)` is `δ[−a − 1] × δ'' × J(δ, −a, 0)`; MW deduce
`Im(D ∘ C(0)) ≅ d × d' × J(δ, −a, 0)`. In the statement, `ι` is induced by `i` on the
target `δ'' × J(δ, −a − 1, 0)` of `N`, `j` is an isomorphism `I(K, u) ≅ Im(D ∘ C(0))` followed
by the inclusion, and `g` is the map through which `D ∘ C(0) ∘ B(0)` factors, which exists
because `p` is surjective and `j` injective; the constant `log q` is absorbed into `g`. The
statement keeps from this only the factorization, not the injectivity of `j`. For `a = 0` the
segment of `J(δ, −a, −1) = J(δ, 0, −1)` is empty and this factor is omitted, following MW's
convention for an empty end (§I.5, printed pp. 612 and 614).

## `SpehDiscretePairResidueHomVanishingStatement`

With the data of `SpehDiscretePairResidueStatement` up to and including
`IsSpehDiscretePairPoint … k s` but without the induction hypothesis, let `k = a + 1` with
`a + 1 ≤ min(ℓ, ℓ')`. Then for every block shape `B`, blocks `K` and parameter `u` with
`IsSpehDiscretePairResidueImage … a s B K u`, every intertwining map `I(J, s) → I(K, u)` is
zero.

Source: MW printed pp. 620–621, assertion (5):
`Hom_G(J(δ, −a − 1, 0) × δ'', d × d' × J(δ, −a, 0)) = {0}`, after the twist by `|det|^{−γ}`
of the section on normalization. MW's proof: by Rodier ([R], Proposition 13) the products
`d' × δ[−j]`, `j = 0, …, a`, are irreducible, so `d' × J(δ, −a, 0) ≅ J(δ, −a, 0) × d'`; and
`J(δ, −a − 1, 0)` is a quotient of `J(δ, −a + 1, 0) × J(δ, −a − 1, −a)`. This reduces (5) to
(6), the vanishing of
`Hom_G(J(δ, −a + 1, 0) × J(δ, −a − 1, −a) × δ'', d × J(δ, −a, 0) × d')`; for `a = 0` the
segment of `J(δ, −a + 1, 0) = J(δ, 1, 0)` is empty and this factor is omitted (MW §I.5,
printed pp. 612 and 614). Let `P = MU` be the standard parabolic subgroup whose Levi
subgroup `M` has all blocks of the size of `ρ`, and `R` the block Levi subgroup carrying
`d ⊗ J(δ, −a, 0) ⊗ d'`. Frobenius reciprocity and the exactness of the Jacquet functor embed
the space in (6) in the space (7)
`Hom_M((J(δ, −a + 1, 0) × J(δ, −a − 1, −a) × δ'')_U, (d ⊗ J(δ, −a, 0) ⊗ d')_{U∩R})`: the
source is the `U`-Jacquet module of the induced source of (6), the target the
`U ∩ R`-Jacquet module of the inducing representation of `R`. The Jacquet module of `d'` is
`ρ[t' + |t − t'|] ⊗ … ⊗ ρ[−t − a − 1]`, so every irreducible subquotient of the target of (7)
ends with `ρ[−t − a − 1]` (8). By Zelevinsky's computation of Jacquet modules of induced
representations ([Z], 1.6), every irreducible subquotient of the source is a shuffle of
subquotients of the Jacquet modules of `J(δ, −a + 1, 0)`, `J(δ, −a − 1, −a)` and `δ''`, and
none of these ends with `ρ[−t − a − 1]`: for `J(δ, −a + 1, 0)` and `δ''` because
`ρ[−t − a − 1]` is not in their cuspidal support, for `J(δ, −a − 1, −a)` by MW Lemma I.6.1,
which makes it a submodule of `J(ρ, −1, 0)[t − a] × … × J(ρ, −1, 0)[−t − a]`. Hence (7) is
zero.

## Use

The three statements imply `SpehDiscretePairResidueStatement`. Off the pole condition the
first makes `N(σ, J, ·)` holomorphic at `s`: it has a presentation `P` regular at `s`, and
comparing `Q` with `P` through `P₀` (uniqueness of normalized presentations) shows that
`Q.num(s)` is `P.num(s)` times the polar factor `1 − q^{−((s'_0 − s'_1) − (s_0 − s_1))}` at
`s' = s`, up to the nonzero denominators; the polar factor vanishes at `s`, so `Q(s) = 0`.
Under the pole condition the second statement gives `ι ∘ Q(s) = j ∘ g`, the third gives
`g = 0`, so `ι ∘ Q(s) = 0` and `Q(s) = 0` because `ι` is injective.
