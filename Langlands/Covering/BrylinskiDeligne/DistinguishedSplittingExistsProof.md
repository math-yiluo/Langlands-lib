# Proof of the existence of distinguished splittings (Gan–Gao, Theorem 6.6 (i))

The theorem `Langlands.Covering.BrylinskiDeligne.distinguishedSplittingExists`
proves the proposition
`Langlands.Covering.BrylinskiDeligne.DistinguishedSplittingExistsStatement`
(module `Langlands.Covering.BrylinskiDeligne.DistinguishedSplitting`) at an
arbitrary universe `u`.

The statement concerns a prime `p`, a `p`-adic field `F : PadicField.{u} p`, an
affine group scheme `G` over `F` with split pinning `P`, a Weyl-invariant
quadratic form `Q`, a bisector datum `δ = (D, η)` of `(P, Q)`, a natural number
`n` with `NeZero n`, a primitive `n`-th root of unity `hζ` in `F` and a
character `ε : μₙ(F) →* ℂˣ`. Assume that the bisector `D` is fair
(`Bisector.IsFair`) and that `η_n` extends from the coroot lattice `Y_sc` to the
cocharacter lattice `Y` (`BisectorDatum.EtaExtends`). Then some splitting family
`χ̃ : SplittingCharacterFamily δ.incarnation n (complexHilbertPairing F n hζ ε)`
has a distinguished splitting function: `χ(a, n y) = 1` for all
`a ∈ Fˣ/Fˣⁿ` and `y ∈ Y`. The theorem adds no hypothesis. `ε` need not be
injective, and the root system may be empty or reducible.

All auxiliary declarations live in the namespace
`Langlands.Covering.BrylinskiDeligne.DistinguishedSplittingExists`.

## Outline

Write `A = Fˣ/Fˣⁿ` (`UnitsModPow F n`), `h` for the complex Hilbert pairing
`complexHilbertPairing F n hζ ε`, `t` for the class of `-1` in `A`, and
`Y_{Q,n}` for the congruence lattice `congruenceLattice (polarization Q.form) n`.
A splitting function is a function `χ : A × Y_{Q,n} → ℂˣ` with

- (b) `χ(a, y₁) χ(a, y₂) = χ(a, y₁ + y₂) h(t, a)^{D(y₁, y₂)}`,
- (c) `χ(a, y) χ(b, y) = χ(ab, y) h(a, b)^{Q(y)}`,
- (d) `χ(a, α^∨_{Q,n}) = h(η(α^∨_{Q,n}), a)⁻¹` for each simple root `α`.

The proof constructs such a function by hand, checks that it is distinguished,
and obtains a splitting family through the surjectivity half of
`splittingFunctionBijective` (module
`Langlands.Covering.BrylinskiDeligne.SplittingFunctionBijectiveProof`), the
Library proof of `SplittingFunctionBijectiveStatement`. The construction uses
only three properties of `h`:

- (H1) skew symmetry, `h(a, b) h(b, a) = 1`;
- (H2) `h(a, a) = h(t, a)`;
- (H3) `h(a, b)ⁿ = 1`.

Only the section on the Hilbert pairing and the final assembly use that `F` is
a `p`-adic field and that `h` is the complex Hilbert pairing.

## Twisted characters

`TwistedProd c` is the central extension of a commutative group `A` by a
commutative group `Z` defined by a bimultiplicative cocycle
`c : A →* A →* Z`: pairs `(z, a)` with
`(z, a)(z', a') = (z z' c(a, a'), a a')`. `TwistedProd.mul_comm'` shows that it
is commutative when `c` is symmetric.

`exists_twisted_character` proves the following. Let `Z` be divisible
(`z ↦ z^k` surjective for `k ≠ 0`), `c` symmetric, and `K ⊆ A` a subgroup with
`c(k, b) = 1` for `k ∈ K`. Then there is `φ : A → Z` with
`φ(a) φ(b) = φ(ab) c(a, b)` and `φ = 1` on `K`. On the subgroup of pairs
`(z, k)` with `k ∈ K`, the first coordinate is a homomorphism to `Z`, because
`c` vanishes there. `Z` is divisible, hence an injective `ℤ`-module
(`Module.Baer.of_divisible`). So this homomorphism extends to a homomorphism
`Φ` on the whole commutative group `TwistedProd c`
(`Module.Baer.extension_property_addMonoidHom`). Put `φ(a) = Φ(1, a)`. The
identity `(1, a)(1, b) = (c(a, b), 1)(1, ab)` gives the coboundary relation.

`complex_units_zpow_surjective` shows that `ℂˣ` is divisible, using that `ℂ`
is algebraically closed.

## The lattice construction

`exists_lattice_function` is a statement about an arbitrary commutative group
`A` with a pairing `h : A →* A →* ℂˣ` satisfying (H1)–(H3) for some `t ∈ A`.
It also takes a free `ℤ`-module `M` of finite rank, a bilinear form `Dm` on `M`
and a submodule `J` given with a Smith normal form, under the following
hypotheses:

- `n ∣ Dm(x, y) + Dm(y, x)` for all `x, y ∈ M`;
- `n ∣ Dm(x, x)` for `x ∈ J`;
- `Dm(x, y) ∈ (2, n)` for `x, y ∈ J`, where `(2, n)` is the ideal of `ℤ`.

It produces `χ₀ : A → M → ℂˣ` with

- `χ₀(a, y₁) χ₀(a, y₂) = χ₀(a, y₁ + y₂) h(t, a)^{Dm(y₁, y₂)}`,
- `χ₀(a, y) χ₀(b, y) = χ₀(ab, y) h(a, b)^{Dm(y, y)}`,
- `χ₀(a, x) = 1` for `x ∈ J`.

The Smith normal form consists of a basis `(eᵢ)` of `M`, indexed by a finite
linearly ordered type, and a basis of `J` of the form `cₖ e_{f(k)}`. Put
`dᵢ = cₖ` if `i = f(k)` and `dᵢ = 0` otherwise. Then `dᵢ eᵢ ∈ J` for every `i`.
Write `wᵢ = Dm(eᵢ, eᵢ)` and `s = h(t, a)`. By (H1) and (H2), `s² = h(a, a)² = 1`.
By (H3), `sⁿ = 1`. Hence `s^k = 1` for every `k ∈ (2, n)`
(`zpow_eq_one_of_mem_span_pair`).

1. *Coordinate functions.* For each `i`, `exists_twisted_character` applied to
   the cocycle `h^{wᵢ}` and the subgroup `Kᵢ` of `dᵢ`-th powers gives `φᵢ` with
   `φᵢ(a) φᵢ(b) = φᵢ(ab) h(a, b)^{wᵢ}` and `φᵢ = 1` on `Kᵢ`. The cocycle is
   symmetric: by (H1) this amounts to `h(a, b)^{2wᵢ} = 1`, and `n ∣ 2wᵢ`. It
   vanishes on `Kᵢ`, since `h(a^{dᵢ}, b)^{wᵢ} = h(a, b)^{dᵢ wᵢ}` and
   `n ∣ dᵢ wᵢ`. This follows from `n ∣ dᵢ² wᵢ = Dm(dᵢ eᵢ, dᵢ eᵢ)`, `n ∣ 2wᵢ`
   and `dᵢ wᵢ = dᵢ² wᵢ − (dᵢ(dᵢ − 1)/2) · 2wᵢ`.
2. *Definition.* Let `T = strictLowerBilinearForm e Dm`, the bilinear form with
   `T(eᵢ, eⱼ) = Dm(eᵢ, eⱼ)` for `j < i` and `0` otherwise (module
   `Langlands.Covering.BrylinskiDeligne.TriangularBilinearForm`). Let
   `Δ = diagonalForm e w`, with `Δ(x, y) = Σᵢ xᵢ yᵢ wᵢ` in the coordinates of
   the basis. Define

   `χ₀(a, y) = (∏ᵢ φᵢ(a^{yᵢ})) · h(t, a)^{T(y, y)}`.

3. *Twisted additivity.* The coboundary relation of `φᵢ` with (H2) gives
   `φᵢ(a^{m}) φᵢ(a^{m'}) = φᵢ(a^{m+m'}) s^{m m' wᵢ}`. Expanding
   `T(y₁ + y₂, y₁ + y₂)` then reduces the first law to
   `s^{Dm(y₁, y₂)} = s^{Δ(y₁, y₂) − T(y₁, y₂) − T(y₂, y₁)}`. The form
   `Dm + T + Tᵗ − Δ` takes the following values on basis pairs `(eᵢ, eⱼ)`:
   `Dm(eᵢ, eⱼ) + Dm(eⱼ, eᵢ)` for `i < j`, `0` for `i = j`, and
   `2 Dm(eᵢ, eⱼ)` for `i > j`. All of them lie in `(2, n)`. A bilinear form
   whose basis values lie in an ideal takes all its values there
   (`bilinForm_mem_of_basis`), so the exponents agree modulo `(2, n)`.
4. *Twisted multiplicativity.* Similarly
   `φᵢ(a^{m}) φᵢ(b^{m}) = φᵢ((ab)^{m}) h(a, b)^{m² wᵢ}`, and `h(t, ·)` is
   multiplicative. This reduces the second law to `n ∣ Dm(y, y) − Δ(y, y)`.
   The form `Dm − T + Tᵗ − Δ` has diagonal `Dm(y, y) − Δ(y, y)`. Its basis
   values are `Dm(eᵢ, eⱼ) + Dm(eⱼ, eᵢ)` for `i < j` and `0` otherwise, all
   divisible by `n`.
5. *Triviality on `J`.* At a basis vector `cₖ e_{f(k)}` of `J`, the term
   `T(cₖ e_{f(k)}, cₖ e_{f(k)})` vanishes. Every factor `φᵢ(a^{yᵢ})` is `1`:
   either the exponent is `0`, or `i = f(k)` and `a^{cₖ} ∈ K_{f(k)}`. On `J` the
   correction `s^{Dm(x, y)}` in the first law is `1`, because `Dm(x, y) ∈ (2, n)`.
   So `χ₀(a, ·)` is additive on `J`. An additive map that vanishes on a basis
   vanishes on `J`.

## The Brylinski–Deligne lattice

The section `Bisector` applies the lattice construction to `M = Y_{Q,n}`, with
`Dm` the restriction of the bisector form `D` to `Y_{Q,n}`.

- `distinguishedSublattice Q n` is the submodule `J = n Y + Y^sc_{Q,n}` of
  `Y_{Q,n}`. It is spanned by the elements `n y` for `y ∈ Y` and by the modified
  simple coroots `α^∨_{Q,n} = n_α α^∨` (`modifiedSimpleCoroot`).
- `dvd_form_add_form`: `D(x, y) + D(y, x)` is the polarization of `Q`
  (`Bisector.polarization_eq`). On `Y_{Q,n}` it is divisible by `n`, by
  definition of the congruence lattice.
- `dvd_modifiedCorootScale_mul` gives `n ∣ n_α Q(α^∨)`, from
  `Dual.degree_dvd_mul_coroot_value_iff` and `modifiedCorootScale_cast`.
- `dvd_form_self_of_mem` proves `n ∣ D(x, x)` for `x ∈ J`, by induction over
  the span. On generators, `D(n y, n y) = n² D(y, y)` and
  `D(n_α α^∨, n_α α^∨) = n_α · n_α Q(α^∨)`. The step for sums uses
  `D(x + y, x + y) = D(x, x) + D(y, y) + (D(x, y) + D(y, x))`.
- `form_mem_span_two_of_mem` proves `D(x, y), D(y, x) ∈ (2, n)` for `x ∈ J` and
  every `y ∈ Y`. This is the only place where fairness enters. For a generator
  `n z` both values are multiples of `n`. For `n_α α^∨` there are three cases.
  If `n_α` is even, both values are even. If `Q(α^∨)` is even, fairness makes
  `D(α^∨, y)` and `D(y, α^∨)` even. If `n_α` and `Q(α^∨)` are both odd, then
  `n_α Q(α^∨)` is odd and divisible by `n`, so `n` is odd and `(2, n) = ℤ`
  (`mem_span_two_of_odd`).

`exists_isDistinguished_splittingFunction` works over an arbitrary field `F`
and any pairing `h` on `Fˣ/Fˣⁿ` satisfying (H1) and (H2). Property (H3) holds
for every such pairing (`pairing_pow_eq_one`, from `UnitsModPow.pow_eq_one`).
The lattice `Y` is free of finite rank, being finitely generated and
torsion-free. `Y_{Q,n}` is then free of finite rank (`congruenceLattice_free`,
`congruenceLattice_finite`). The Smith normal form of `J` is
`Submodule.smithNormalForm` applied to `Module.finBasis ℤ Y_{Q,n}`. With `χ₀`
from the lattice construction and `ψ : Y → Fˣ/Fˣⁿ` the extension of `η_n`
supplied by `EtaExtends`, the splitting function is

`χ(a, y) = h(ψ(y), a)⁻¹ · χ₀(a, y)`.

- (b) and (c) hold because `y ↦ h(ψ(y), a)⁻¹` is additive in `y` and
  multiplicative in `a`. The exponent `Dm(y, y)` is `Q(y)`, by the diagonal
  property `Bisector.diagonal`.
- (d): `α^∨_{Q,n}` lies in `J`, so `χ₀(a, α^∨_{Q,n}) = 1`. By `coe_modifiedCoroot`
  and the defining equation of `ψ`, read through `corootLatticeHom_apply` and
  `corootLatticeInclusion_simpleCorootBasis`, `ψ(α^∨_{Q,n})` is the class of
  `η(n_α α^∨)`.
- Distinguished: `n y ∈ J`, so `χ₀(a, n y) = 1`, and `ψ(n y) = ψ(y)ⁿ = 1` in
  `Fˣ/Fˣⁿ`.

## The Hilbert pairing

The section `Hilbert` proves (H1) and (H2) for `complexHilbertPairing F n hζ ε`
and every `ε`. By `complexHilbertPairing_mk`, on classes of units the pairing is
`ε` applied to the norm residue symbol. That symbol is the Steinberg symbol
`KTheory.hilbertNormResidueSteinbergSymbol hζ` (module
`Langlands.KTheory.HilbertNormResidueMilnorK2`). The laws used are those of
module `Langlands.KTheory.MilnorK2Laws`.

- `complexHilbertPairing_mul_swap` follows from `SteinbergSymbol.mul_swap`.
- `complexHilbertPairing_self` follows from `SteinbergSymbol.neg_self`,
  `{a, -a} = 1`. Writing `-a = (-1) a` gives `{a, -1}{a, a} = 1`, and
  `SteinbergSymbol.swap` turns this into `{a, a} = {-1, a}`.

The local topology, valuation relation and local-field structure needed by
these lemmas are the canonical ones of the `p`-adic field
(`F.canonicalTopologicalData`), as in module
`Langlands.Covering.BrylinskiDeligne.LocalLGroup`.

## Assembly

`distinguishedSplittingExists_of_bijective` derives
`DistinguishedSplittingExistsStatement.{u}` from
`SplittingFunctionBijectiveStatement.{u}`. It builds the distinguished
splitting function of `exists_isDistinguished_splittingFunction` for the
complex Hilbert pairing, then takes a preimage under the bijection
`SplittingCharacterFamily.toSplittingFunction`. The final theorem
`distinguishedSplittingExists` applies it to the Library theorem
`splittingFunctionBijective`. The bijectivity statement is used only through
that theorem, never as a hypothesis of the final theorem.

## Comparison with the source

Gan–Gao prove Theorem 6.6 (i) through Proposition 6.5 (ii) and Obstructions 1–3.
They obtain genuine characters of the covering torus by Pontryagin duality,
using that this torus is abelian, and observe that Obstructions 1–3 vanish
when `η_n` extends to `Y`. The Lean proof does not use the covering torus. It works directly with
conditions (b)–(d) of Lemma 6.1, as formulated in the module
`Langlands.Covering.BrylinskiDeligne.DistinguishedSplitting`, and replaces the
duality argument by the following:

- one application of the divisibility of `ℂˣ` per coordinate of a Smith normal
  form basis;
- a strictly lower triangular correction for the bisector;
- an explicit twist by the extension `ψ` of `η_n`.

The extension `ψ` of `η_n` is used exactly as in the source, to remove the
obstructions: it makes condition (d) and the distinguished condition compatible.
Fairness enters the Lean proof only through `D(J, Y) ⊆ (2, n)`. In Gan–Gao it
enters through the identity (6.2). This lattice argument was written for the
Library; it does not follow a printed proof.

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for
  Brylinski–Deligne extensions*, Astérisque 398 (2018), 187–275 (literature ID
  `gan-gao-2018-langlands-weissman-program`):
  - §2.7, fair bisectors, printed p. 202 (PDF p. 220);
  - §6.1, Lemma 6.1 (b)–(d), printed pp. 218–219 (PDF pp. 236–237);
  - (6.2), Obstructions 1–2 and Proposition 6.5, printed p. 220 (PDF p. 238);
  - §6.4, condition (a″), Obstruction 3 and Theorem 6.6, printed p. 221
    (PDF p. 239).
- Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine
  angew. Math. 696 (2014), 89–141, Definition 2.11 (fair bisectors), printed
  p. 102 (PDF p. 14) (literature ID `weissman-2014-split-metaplectic-groups`).
- John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971), §11, printed pp. 94–95 (PDF pp. 98–99). This gives the
  identity `c(x, -x) = 1` and the skew symmetry of a Steinberg symbol
  (literature ID `milnor-1971-introduction-algebraic-k-theory`).
