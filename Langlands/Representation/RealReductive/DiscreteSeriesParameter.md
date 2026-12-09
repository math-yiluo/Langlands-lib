# The infinitesimal character and the discrete series of a Harish-Chandra parameter

Module `Langlands.Representation.RealReductive.DiscreteSeriesParameter`, namespace
`Langlands.RealReductive`. Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group
with Lie algebra `𝔤 = R.lieAlgebra`, complexification `𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`,
compact part `𝔨 = R.realKAlgebra`, `𝔭 = R.pSpace`, and centre `Z(𝔤_ℂ) = R.envelopingCenter` of
the universal enveloping algebra `U(𝔤_ℂ)` (module `Langlands.Representation.RealReductive.LieAlgebra`),
split component `𝔞_G = R.lieSplitComponent`, `A_G = R.splitComponent` and
`⁰G = R.zeroGroup` (module `…RealReductive.SplitComponent`), adjoint actions `R.adjoint` and
`R.complexAdjoint` (module `…RealReductive.InnerType`), regular elements `R.IsRegular` (module
`…RealReductive.Regular`), discrete series `IsDiscreteSeries` (module `…RealReductive.Tempered`)
and regular character functions `IsRegularCharacterFunction` (module
`…RealReductive.RegularCharacter`). Compact and elliptic Cartan subalgebras
(`R.IsCompactCartan`, `R.IsEllipticCartan`) and the compact Cartan subgroup
`R.compactCartanSubgroup 𝔥` are those of the module `…RealReductive.CompactCartan`; root spaces,
positive systems, the half sum `rho`, the pairing `rootPairing`, Harish-Chandra parameters,
`compactWeylGroup`, `weylNormalizer` and `weylAct` are those of the module
`…RealReductive.HarishChandraParameter`. The module is the item D7.1‴ of the design note
`notes/representation/real-reductive-groups-design.md` (work package WP7). A Greek `λ` is
written `lam` in Lean.

## The infinitesimal character of a parameter

`R.IsInfinitesimalCharacterOfParameter 𝔥 Δ λ ν χ` takes a Lie subalgebra `𝔥` of `𝔤`, a set `Δ`
of forms on `𝔟 = 𝔥 ⊓ R.realKAlgebra`, forms `λ : 𝔟 →ₗ[ℝ] ℂ` and `ν : 𝔞_G →ₗ[ℝ] ℂ`, and a
function `χ : Z(𝔤_ℂ) → ℂ`. It holds when

- `𝔥` is an elliptic Cartan subalgebra (θ-stable, split rank `0`), so `𝔥 = 𝔟 ⊕ 𝔞_G`;
- `Δ` is a positive system of the roots of `𝔟` (`R.IsPositiveSystem 𝔟 Δ`);
- there are a type `W` in the universe of `𝔸`, a complex vector space structure on it, a
  morphism of complex Lie algebras `ρ : 𝔤_ℂ →ₗ⁅ℂ⁆ End_ℂ(W)` and a vector `w ≠ 0` such that
  `ρ(Y) w = 0` for every `Y` in the root space of every `α ∈ Δ`,
  `ρ(1 ⊗ X) w = (λ(X) − ρ_Δ(X)) w` for `X ∈ 𝔟`, `ρ(1 ⊗ X) w = ν(X) w` for `X ∈ 𝔞_G`, and
  `z · w = χ(z) w` for `z ∈ Z(𝔤_ℂ)`, where `U(𝔤_ℂ)` acts on `W` through Mathlib's
  `UniversalEnvelopingAlgebra.lift ℂ ρ`.

The design note states the last clause for an elliptic `𝔥` and a positive system `Δ`; the
definition includes these two conditions as conjuncts, so that it holds only in that setting.
The universe of `W` is that of `𝔸`, which holds `U(𝔤_ℂ)` and its quotients, such as Verma
modules.

## Mathematical content (not proved here)

`𝔥_ℂ = 𝔟_ℂ ⊕ 𝔞_{G,ℂ}` is a Cartan subalgebra of `𝔤_ℂ`, and the roots of `(𝔤_ℂ, 𝔥_ℂ)` are the
roots of `𝔟` extended by `0` on the central `𝔞_G`. A vector `w` as above is a highest weight
vector of weight `(λ − ρ_Δ, ν)`. By Knapp 1986, Lemma 8.17 and (8.24)–(8.25), a central `z`
lies in `γ′(z) + Σ_{α ∈ Δ} U(𝔤_ℂ) E_α` and acts on `w` by `γ′(z)(λ − ρ_Δ, ν) = γ(z)(λ, ν)`,
`γ` the Harish-Chandra homomorphism. The Verma module of that highest weight provides `W`
(printed p. 221). So for each elliptic `𝔥` and positive system `Δ` exactly one `χ` qualifies,
`χ_{(λ,ν)} = γ(·)(λ, ν)`, and it does not depend on `Δ` (Theorem 8.18). The module proves none
of these facts.

The form `ν` is needed because `𝔟_ℂ` is not a Cartan subalgebra of `𝔤_ℂ` when `𝔞_G ≠ 0`:
without the clause on `𝔞_G`, the characters `χ_{(λ,ν)}` for every `ν` would qualify. When
`𝔞_G = 0`, for instance when `𝔥` is a compact Cartan subalgebra, `ν = 0` is the only form.

The centre `R.envelopingCenter` is `Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤_ℂ)`,
the centre used by `Langlands.Archimedean.HasInfinitesimalCharacter` (module
`Langlands.Representation.Archimedean.RealGenericLargeReduction`) for `L = 𝔤_ℂ`. A
representation has the infinitesimal character of the parameter `(λ, ν)` when `Z(𝔤_ℂ)` acts on
its Harish-Chandra module by a `χ` satisfying this predicate.

`R.compactPartInclusion 𝔥 : (𝔥 ⊓ R.realKAlgebra) →ₗ[ℝ] 𝔥` is the inclusion of `𝔟` in `𝔥`
(Mathlib's `LieSubalgebra.inclusion`). For a compact Cartan subalgebra `𝔥` the two Lie
subalgebras coincide, but their types differ, and forms and positive systems on `𝔥` are carried to
`𝔟` by composing with this map: the infinitesimal character of a form `λ` on a compact `𝔥` with
respect to a positive system `Δ` of the roots of `𝔥` is a `χ` with
`R.IsInfinitesimalCharacterOfParameter 𝔥 ((· ∘ₗ R.compactPartInclusion 𝔥) '' Δ)
(λ ∘ₗ R.compactPartInclusion 𝔥) 0 χ`.

## The discrete series of a parameter

- `R.positiveRootsOfForm 𝔥 λ` is the set of roots `α` of `𝔥` with `⟨λ, α⟩ > 0`
  (`rootPairing`). For a regular `λ` this is the positive system that makes `λ` dominant; the
  module does not prove this.
- `R.IsDiscreteSeriesCharacterFormula 𝔥 λ Θ`, for a Lie subalgebra `𝔥`, a form
  `λ : 𝔥 →ₗ[ℝ] ℂ` and a function `Θ : ⁰G → ℂ`, holds when there are functions `ξ` from
  `W = R.compactWeylGroup 𝔥 = W(B : G⁰)` to the characters of `B = R.compactCartanSubgroup 𝔥`,
  `d : W → ℂ`, and `ζ` from forms to the characters of `B`, such that every `ξ w` is continuous,
  and, with `Δ⁺ = R.positiveRootsOfForm 𝔥 λ` and `ρ = rho Δ⁺`:
  - for every `n ∈ N_{G⁰}(B)` (`weylNormalizer`) such that `Ad(n)` and `Ad(n)⁻¹` map `𝔥` into
    itself, with class `w ∈ W`, the character `ξ w` has differential `n · λ − ρ`
    (`IsCharacterDifferential`, `weylAct`), and `d w = det(Ad(n)|_𝔥)` (`LinearMap.det` of the
    restriction of `R.adjoint n`);
  - for `α ∈ Δ⁺`, `b ∈ B` and `Y` in the root space of `−α`, `Ad(b) Y = ζ_α(b) Y`
    (`complexAdjoint`): `ζ_α` is the character `ξ_{−α}` by which `B` acts on that root space;
  - for every `g ∈ ⁰G` that lies in `B` and is regular (`R.IsRegular`),
    `Θ(g) ∏_{α∈Δ⁺} (1 − ζ_α(g)) = (−1)^q Σ_{w∈W} d(w) ξ_w(g)` with
    `q = (dim 𝔭 − dim 𝔞_G)/2` (natural-number division).

  The predicate is stated on its own so that a given function `Θ`, for instance a character
  computed by other means, can be compared with the formula; it says nothing about `Θ` off `B`.
- `R.IsDiscreteSeriesOfParameter 𝔥 λ μ δ`, for a Lie subalgebra `𝔥`, a form `λ : 𝔥 →ₗ[ℝ] ℂ`, a
  measure `μ` on `⁰G` (with its Borel structure) and a Hilbert representation `δ` of `G`, holds
  when
  - `𝔥` is a compact Cartan subalgebra, and `λ` is a Harish-Chandra parameter
    (`IsHarishChandraParameter`) and regular (`IsRegularParameter`);
  - `μ` is a Haar measure (Mathlib `MeasureTheory.Measure.IsHaarMeasure`), `δ` is irreducible
    (`HilbertRepresentation.IsIrreducible`), and `IsDiscreteSeries R δ μ`;
  - there are a character `η` of `A_G` and a function `Θ : ⁰G → ℂ` with
    `IsRegularCharacterFunction δ η μ Θ` (there `η` is the argument written `χ`; it is not an
    infinitesimal character) and `R.IsDiscreteSeriesCharacterFormula 𝔥 λ Θ`.

The product is a `finprod` over `Δ⁺` and the sum a `finsum` over `W`. Both sets are finite: the
roots of `𝔥` are finitely many, and `W(B : G⁰)` acts faithfully on `𝔥` as a subgroup of the Weyl
group of the roots (Knapp 1986, Chapter IX, printed p. 310). The module proves neither fact. For
a compact Cartan subalgebra, `B` is connected with Lie algebra `𝔥`, so every `n` normalizing `B`
has `Ad(n) 𝔥 = 𝔥`. So every class `w` has representatives satisfying the two conditions on
`Ad(n)`, and `ξ w` and `d w` are determined (`B` is connected, so a continuous character is
determined by its differential). Writing `wλ = n · λ`, the
identity reads `Θ(b) ∏_{α∈Δ⁺} (1 − ξ_{−α}(b)) = (−1)^q Σ_w det(w) ξ_{wλ−ρ}(b)` on the regular
elements `b` of `B`. Since `𝔞_G = 0` when `𝔥` is a compact Cartan subalgebra,
`q = ½ dim 𝔭 = ½ dim(⁰G/K)`. The regular elements of `B` are taken in the sense of D13.1, as
elements of `⁰G`; `Θ` is defined on `⁰G`, and the elements of `⁰G` lying in `B` are those on
which the identity is required.

The Haar measure is part of the definition because `IsDiscreteSeries` and
`IsRegularCharacterFunction` accept any measure. For `μ = 0` every function `Θ` satisfies the
trace identity of `IsRegularCharacterFunction`, and for `G = U(1)`, the trivial `δ` and `μ = 0`
every `Θ_n(z) = zⁿ` would satisfy the formula. For a Haar measure, `Θ` is determined on the regular
elements of `⁰G`: two regular character functions of `δ` are continuous there and have the same
integrals against the test functions, so they agree `μ`-almost everywhere, hence everywhere on the
open regular set, as `μ` is positive on non-empty open sets.

## Mathematical content of the character formula (not proved here)

The regular elements of `B` are those with `ξ_α(b) ≠ 1` for every root `α`: the Weyl
discriminant of `b` is `∏_α (1 − ξ_α(b))`. So the product on the left does not vanish there,
and dividing by it gives `Θ(b) = (−1)^q Σ_w det(w) ξ_{wλ−ρ}(b) / ∏_{α∈Δ⁺} (1 − ξ_{−α}(b))`,
Knapp's normalization. Where a character `ξ_ρ` of `B` with differential `ρ` exists, this is
Knapp 1986, Theorem 12.7 (a), printed p. 436: the numerator `(−1)^q Σ_{w∈W_K} det(w) ξ_{wλ}`
over the Weyl denominator `ξ_ρ ∏_{α∈Δ⁺} (1 − ξ_{−α})`, with `W(B : G⁰) = W_K`.

For a fixed positive system `Δ₀⁺` with half sum `ρ₀`, let `S` be the set of `β ∈ Δ₀⁺` with
`⟨λ, β⟩ < 0`. Then `∏_{α∈Δ⁺} (1 − ξ_{−α}) = (−1)^{|S|} ξ_{ρ₀−ρ} ∏_{α∈Δ₀⁺} (1 − ξ_{−α})`, and
the identity becomes
`Θ(b) ∏_{α∈Δ₀⁺} (1 − ξ_{−α}(b)) = (−1)^q ε₀(λ) Σ_w det(w) ξ_{wλ−ρ₀}(b)` with
`ε₀(λ) = (−1)^{|S|} = sign ∏_{α∈Δ₀⁺} ⟨λ, α⟩`, Harish-Chandra's normalization with one positive
system and the sign `ε(λ)` (Harish-Chandra 1966, §1, printed p. 3). In this form the characters
`ξ_{wλ−ρ₀}`, `w ∈ W`, are distinct for regular `λ`, and characters of `B` are linearly
independent; so if `δ` satisfies the predicate for regular `λ` and `λ′`, then `λ′` is
`W(B : G⁰)`-conjugate to `λ`.

Comparison with Harish-Chandra's theorem. Harish-Chandra 1966 works with a connected semisimple
group that is *acceptable* (§39, printed p. 90: `ρ` is the differential of a character `ξ_ρ`
of `B`), and Theorem 16 (§41, printed p. 96) quantifies over `L′`, the regular elements of the
lattice `L` of differentials of characters of `B` (§1, printed p. 3). For such a `G` with
compact Cartan subgroup `B`, `λ ∈ L` if and only if `λ − ρ ∈ L`, so the regular Harish-Chandra
parameters of this module are exactly `L′`. For `λ ∈ L′` the theorem gives a unique discrete
series `ω(λ)` with character `(−1)^q ε(λ) Θ_λ`, every discrete series is some `ω(λ)`, and
`ω(λ₁) = ω(λ₂)` if and only if `λ₁` and `λ₂` are conjugate under `W_G`, which for connected `G`
is `W(B : G⁰) = W(B : G)`. With the uniqueness above, `δ` then satisfies the predicate for `λ`
if and only if `δ` is equivalent to `ω(λ)`.

The predicate itself is stated on the shifted lattice (`λ − ρ` analytically integral) and does
not assume acceptability. For a group that is not acceptable, regular Harish-Chandra parameters
lie outside `L′`: for `SO(3)`, with a `2π`-periodic coordinate on the torus `B = SO(2)`, the
positive root has weight `1` and `ρ` has weight `½`, and for the trivial representation and
`λ = ρ` the identity reads `Θ(b)(1 − ξ_{−α}(b)) = 1 − ξ_{−α}(b)`, which holds. For such groups
Theorem 16 does not apply directly; the comparison passes through a finite cover on which `ρ`
exponentiates, which this page does not carry out, and the module asserts no classification.

The predicate is intended for connected groups: the limits of discrete series apply it to the
identity component `H⁰` (`R.identityComponent`), and the parametrization and character
statements of the design note apply it to a connected `⁰G`. It is defined for every `R`. For a
disconnected `G` the sum runs only over `W(B : G⁰)`, and the restriction to `G⁰` of a discrete
series of `G` can be a sum of several discrete series of `G⁰`, whose characters on `B` add up;
such a representation need not satisfy the predicate for any `λ`, so for a disconnected `G` the
predicate is not a classification of the discrete series.

If `T` is a bounded linear isomorphism intertwining two Hilbert representations that are unitary
on `⁰G`, the predicate passes from one to the other: irreducibility passes through `T`, `T` and
`T*` preserve the `K`-finite vectors, the coefficients stay square integrable, and the integrated
operators are conjugate by `T`, so they have the same traces.

## Sources

- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), §1,
  printed p. 3 (one positive system and the sign `ε`), and §41, Theorem 16, printed p. 96, with
  its proof, printed pp. 96–100.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: §VIII.5, printed pp. 219–221 (Lemma 8.17, the
  Harish-Chandra homomorphism (8.24)–(8.25), Theorem 8.18 on the independence of the positive
  system, and the action of the centre on the canonical generator of a Verma module);
  Theorem 12.7 (a)–(b), printed p. 436 (the character of a discrete series on the compact
  Cartan subgroup); Chapter IX, printed p. 310 (`W_K` and the Weyl group of the roots).
