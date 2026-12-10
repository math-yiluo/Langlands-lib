# Steps of the proof of MW §I.6.2, Lemma (i)

Module `Langlands.Representation.NormalizedIntertwining.SpehDiscretePairInputs`. It concerns
part (i) of the Lemma of §I.6.2 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann.
Sci. ÉNS (4) 22 (1989) (`moeglin-waldspurger-1989-residual-spectrum`, printed pp. 618–621;
PDF page = printed page − 603), stated in the module `SpehPairDominationInputs` as
`SpehDiscretePairHolomorphyStatement`. The file defines two predicates and states three
propositions; it contains no proof. The propositions are the two halves of the induction step
of MW's proof and the implication that derives the lemma from them.

Let `F` be a \(p\)-adic field with its canonical topology, `ψ` a unitary additive character of
`F` and `ν` a Haar measure on `F` self-dual for `ψ`. All representations are smooth and
complex, with values in `SmoothRep.{0, uF, max uF uV}`. Write `π[x]` for the twist of `π` by
`|det|^x`, `×` for normalized parabolic induction, `q` for the residue cardinality of `F`
and `q^{−x}` for `RankinSelberg.spectralPoint q x`.

## Common data

The data are those of `SpehDiscretePairHolomorphyStatement`, with the same binders in the same
order:

- `n, n' > 0` and irreducible, unitarizable, square-integrable representations `δ` of
  `GL_n(F)` and `δ'` of `GL_{n'}(F)`;
- their parameters `(ρ, t)` and `(ρ', t')` (MW §I.3, printed p. 610), given as segments `Δ`,
  `Δ'` of degrees `n`, `n'` with `IsSegmentHead Δ δ` and `IsSegmentHead Δ' δ'`, and
  unitarizable supercuspidal representations `ρ`, `ρ'` representing their midpoints;
  `t = (Δ.length − 1)/2` and `t' = (Δ'.length − 1)/2`;
- `k ≥ 0` and blocks `J` on the shape `Shahidi.twoBlocks ((k + 1) n) n'` (written with
  `(0 + 1) n'`) with `IsSpehBlock … δ k (J 0)` and `IsSpehBlock … δ' 0 (J 1)`: `J 0` is a
  Speh block `J(δ, −k/2, k/2)` and `J 1` is isomorphic to `δ'` (see `IsSpehBlock`);
- the transposition `σ = Equiv.swap 0 1` and a point `s = (c, c') ∈ ℂ²`.

With `δ_c = δ[i Im c]` and the real ends `a = Re c − k/2`, `b = Re c + k/2`, the twisted
blocks are `J(δ_c, a, b)` and `δ'[c']`, and `b' = Re c'`.

## `IsSpehDiscretePairPoint`

`IsSpehDiscretePairPoint F Δ Δ' ρ ρ' k s` is the condition on `s` in
`SpehDiscretePairHolomorphyStatement`: (a) `ρ ⊗ |det|^{i Im(c − c')} ≅ ρ'`, with the ranks of
`Δ` and `Δ'` equal, and (b) `Re c + k/2 + |t − t'| = Re c'`, i.e. `b' = b + |t − t'|`. Both
conditions depend on `s` only through `c − c'`. After a twist of both blocks by `|det|^{−b}`
and twists by unitary characters, the pair becomes MW's `J(δ, −k, 0) ⊗ δ'[|t − t'|]` at the
point `0`, with `ρ' = ρ`; MW's `a` is `k`.

## `SpehDiscretePairHolomorphicBelow`

`SpehDiscretePairHolomorphicBelow F ψ ν hn hn' δ δ' Δ Δ' ρ ρ' k` is the induction hypothesis
of MW's proof: for every `j < k`, every pair of blocks `J₁` on
`Shahidi.twoBlocks ((j + 1) n) n'` with `IsSpehBlock … δ j (J₁ 0)` and
`IsSpehBlock … δ' 0 (J₁ 1)`, and every `s₁` with `IsSpehDiscretePairPoint … j s₁`, the operator
`N(σ, J₁, ·)` is holomorphic at `s₁` (`IsNormalizedHolomorphicAt`). That is, the conclusion of
`SpehDiscretePairHolomorphyStatement` for the shorter Speh blocks of the same `δ`, with the
same `δ'` and the same parameters. For `k = 0` it holds vacuously.

## `SpehDiscretePairSimplePoleStatement`

Assume `SpehDiscretePairHolomorphicBelow … k` and `IsSpehDiscretePairPoint … k s`, and put
`s₀ = c − c'` and `s'₀ = s'_0 − s'_1`. Then there are a presentation `P₀` of `N(σ, J, ·)`
(`IsNormalizedPresentation`) and a rational family `Q` from `I(J, s')` to `I(σJ, σs')`, regular
at `s`, such that for all `s' ∈ ℂ²`

`P₀.den(χ_{s'}) · Q.num(s') = Q.den(χ_{s'}) · (1 − q^{s₀ − s'₀}) · P₀.num(s')`.

So the family `s' ↦ (1 − q^{s₀ − s'₀}) N(σ, J, s')` is holomorphic at `s`: the operator has at
most a simple pole at `s`, along the hyperplane `s'₀ = s₀`. The format is that of the second
half of clause (2) of `DiscretePairPoleStatement`.

This is the first half of MW's induction step (printed pp. 619–620), in MW's normalization
with `a + 1` in place of `k`. By the construction of Langlands quotients there are a
surjection `p : δ × J(δ, −a, −1) × δ[−a − 1] → J(δ, −a − 1, 0)` and an injection
`i : J(δ, −a − 1, 0) → δ[−a − 1] × J(δ, −a, −1) × δ`, and with `δ'' = δ'[|t − t'|]` the
diagram (1) gives `i ∘ N(σ, π_{a+1}, s) ∘ p = A(s) = D(s) ∘ C(s) ∘ B(s)`, where `B`, `C`, `D`
are normalized operators of four blocks. Then:
(2) `B(s)` is holomorphic at `0` by MW §I.1 (2);
(3) `C(s)` is holomorphic at `0` by the induction hypothesis for `J(δ, −a, 0) ⊗ δ''`; MW
Lemma I.2 (ii) (printed p. 610) gives the irreducibility of the shorter induced
representation and MW Lemma I.2 (iii) the nonvanishing of the bottom arrow of the diagram,
which together give the image `δ[−a − 1] × δ'' × J(δ, −a, 0)` of `C(0)`;
(4) `D(s)` comes from `N(σ, δ[−a − 1] ⊗ δ'', ·)`, which by MW Lemma I.4 has at most a simple
pole at `0`, and has one exactly when `ρ ≅ ρ'` and `0 ≤ a ≤ t + t' − |t − t'|`.
Hence `A(s)`, and with it `N(σ, π_{a+1}, s)`, has at most a simple pole at `0`; when the pole
condition of (4) fails it is holomorphic there. For `k = 0` (MW's case `a = 0`) MW apply
Lemma I.4 directly: `N(σ, J, ·)` is holomorphic at `s`, since `Re s₀ = −|t − t'|`.

## `SpehDiscretePairResidueStatement`

Assume `SpehDiscretePairHolomorphicBelow … k` and `IsSpehDiscretePairPoint … k s`. Let `P₀`
be a presentation of `N(σ, J, ·)` and `Q` a rational family regular at `s` with
`P₀.den · Q.num = Q.den · (1 − q^{s₀ − s'₀}) · P₀.num`, as in
`SpehDiscretePairSimplePoleStatement`. Then `Q.value s = 0`. Since
`1 − q^{s₀ − s'₀} = (s'₀ − s₀) log q + O((s'₀ − s₀)²)`, the value of `Q` at `s` is `log q` times
the residue of `N(σ, J, ·)` at `s` along the hyperplane `s'₀ = s₀`; the statement says that
this residue is zero. It does not depend on the choice of `P₀` and `Q`.

This is the second half of MW's induction step (printed pp. 620–621), in the case where the
pole condition `ρ ≅ ρ'`, `0 ≤ a ≤ t + t' − |t − t'|` of (4) (printed p. 619) holds. By MW
Lemma I.6.1 (printed pp. 615–616) the residue of `N(σ, δ[−a − 1] ⊗ δ'', ·)` has image
`d × d'`. Here `d'` is the unique irreducible submodule of
`ρ[t' + |t − t'|] × ⋯ × ρ[−t − a − 1]` and `d` the unique irreducible submodule of
`ρ[t − a − 1] × ⋯ × ρ[−t' + |t − t'|]`; these are the essentially square-integrable
representations of the union and of the intersection of the segments of `δ[−a − 1]` and
`δ''`. Since `ρ` is unitary, either nonempty segment gives a representation that is
square-integrable modulo the center (in the sense of `IsSquareIntegrableModCenter`) exactly
when its midpoint is zero; for example `t = 2`, `t' = 1`, `a = 1` give the intersection
`{0}` and `d = ρ[0]`. At the endpoint `a = t + t' − |t − t'| = 2 min(t, t')` the
intersection is empty (its upper end `t − a − 1` is one less than its lower end
`−t' + |t − t'|`), and, following the convention of MW §I.6.1 (printed p. 615), the factor
`d` is omitted from the residue image and from (5)–(8) below. So `i ∘ N`, `N` the residue of
`N(σ, π_{a+1}, ·)`, is a `G`-morphism from the induced representation of `π_{a+1}` to
`d × d' × J(δ, −a, 0)`, and MW's (5) says that there is no nonzero such morphism; hence
`N = 0`. MW prove (5) as follows. For `j = 0, …, a` the products `d' × δ[−j]` are irreducible
(Rodier, MW's reference [R], Proposition 13), so `d' × J(δ, −a, 0) ≅ J(δ, −a, 0) × d'`, and
`J(δ, −a − 1, 0)` is a quotient of `J(δ, −a + 1, 0) × J(δ, −a − 1, −a)`; so (5) reduces to (6),
the vanishing of `Hom_G(J(δ, −a + 1, 0) × J(δ, −a − 1, −a) × δ'', d × J(δ, −a, 0) × d')`. Let
`P = MU` be the standard parabolic subgroup whose Levi `M` has only blocks `GL(n, F)`, `n`
the size of `ρ`, and `R` the Levi subgroup of which `d ⊗ J(δ, −a, 0) ⊗ d'` is a
representation. By Frobenius reciprocity and the exactness of the Jacquet functor the space
in (6) embeds in the space (7)
`Hom_M((J(δ, −a + 1, 0) × J(δ, −a − 1, −a) × δ'')_U, (d ⊗ J(δ, −a, 0) ⊗ d')_{U ∩ R})`,
whose target is the `U ∩ R`-Jacquet module of the inducing representation of `R`, not the
`U`-Jacquet module of the induced representation. Since the Jacquet module of `d'` is
`ρ[t' + |t − t'|] ⊗ ⋯ ⊗ ρ[−t − a − 1]`, every subquotient of
`(d ⊗ J(δ, −a, 0) ⊗ d')_{U ∩ R}` ends with `ρ[−t − a − 1]` (8). By Zelevinsky's computation of
the Jacquet modules of induced representations ([Z], 1.6), and MW Lemma I.6.1 for
`J(δ, −a − 1, −a)`, no subquotient of the `U`-Jacquet module of the source has this form; so
the space (7) is zero. For `k = 0` the statement follows from MW Lemma I.4 as in the previous
section.

## `SpehDiscretePairReductionStatement`

`SpehDiscretePairSimplePoleStatement` and `SpehDiscretePairResidueStatement` together imply
`SpehDiscretePairHolomorphyStatement`. All four are at the universe levels `uF`, `uV`.

This is MW's induction on the length of the Speh block (printed p. 618: "On va démontrer (i)
par récurrence sur a"), in strong form: for fixed `δ`, `δ'` and parameters, the conclusion for
all `j < k` is `SpehDiscretePairHolomorphicBelow … k`. At a point `s` with
`IsSpehDiscretePairPoint … k s`, the first statement gives `P₀` and `Q`, with `Q` regular on a
neighbourhood of `s`. Every point `s'` of the hyperplane `s'_0 − s'_1 = c − c'` also satisfies
`IsSpehDiscretePairPoint … k s'`, so the second statement, applied at the points of this
hyperplane near `s` with the same `P₀` and `Q`, shows that the numerator of `Q` vanishes there.
Near `s`, `1 − q^{s₀ − s'₀}` vanishes only on this hyperplane, and dividing the numerator of `Q`
by it gives a presentation of `N(σ, J, ·)` regular at `s` (MW: "Il résulte de (5), que
N = 0, i.e. N(σ, π_{a+1}, s) est holomorphe en s = 0").
