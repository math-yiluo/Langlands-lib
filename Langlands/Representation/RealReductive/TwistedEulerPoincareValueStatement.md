# The twisted Euler–Poincaré number of the cohomological representation of `GL_n(ℂ)`

Module `Langlands.Representation.RealReductive.TwistedEulerPoincareValueStatement`,
namespace `Langlands.RealReductive`. The module states one proposition,
`TwistedEulerPoincareValueStatement n`, and does not prove it. It is the item S11.4 of the
design note `notes/representation/real-reductive-groups-design.md` (WP11). It combines the
vocabulary of `TwistedEulerPoincareFunctionStatement` (a structure `R` of linear real
reductive group on `GL_n(ℂ)`, Harish-Chandra modules, and the twisted Euler–Poincaré number
`R.HasTwistedEulerPoincare` of the module `Langlands.Representation.RealReductive.Cohomology`)
with that of `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs`
(`ComplexGroupRepresentation n`, `HasInfinitesimalCharacterOfWeight`, `baseChangeWeight`,
`complexification`, `IsComplexTangent`) and the highest weights `IsHarrisUnitaryHighestWeight`
of `Langlands.Shimura.Unitary.UnitaryArchimedeanCoefficient` (upper triangular Borel
subalgebra, diagonal coordinates).

## Statement

- **The group and the involution.** `σ(X) = J X* J` with `J` Hermitian is an involution of
  `MatrixAlgebra n = Unit → M_n(ℂ)` (so `J² = 1`), and `θ(g) = σ(g)⁻¹` (`σ.inverseUnits`).
  `R` is a structure of linear real reductive group on `GL_n(ℂ) = (MatrixAlgebra n)ˣ` with
  `R.toUnits` the identity and `R.dagger` the conjugate transpose (`compactInvolution n`).
  So `K = R.maximalCompact = U(n)`, which `θ` preserves. `dθ` is the complexified
  differential of `θ`: `dθ (1 ⊗ X) = 1 ⊗ (-σ(X))` on the real Lie algebra.
- **The coefficients.** `κ : Fin n → ℤ` is strictly decreasing. `F` is a finite-dimensional
  continuous representation of `GL_n(ℂ)` on a Hilbert space. `ξ` is a representation of
  `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` on `F.Space`: irreducible, of highest weight `(κ, -w₀κ)`
  (`fun b => baseChangeWeight κ (!b)`: `κ` on the holomorphic factor, `k ↦ -κ(n-1-k)` on the
  antiholomorphic one), and the differential of `F`: along every curve `c` through `1` with
  tangent `X`, `t ↦ F(c(t)) x` has derivative `ξ(X, X̄) x` at `0`. `(ρF, dF)` is the
  Harish-Chandra module of `F`. `θ_F` is a bounded operator with `θ_F F(g) = F(θ g) θ_F` and
  `θ_F² = 1`, and `θ_FK` its restriction to the Harish-Chandra space.
- **The representation.** `P` is a unitary irreducible representation
  (`ComplexGroupRepresentation n`), and `V` a Hilbert representation of `GL_n(ℂ)` with a
  continuous linear isomorphism `U : V → P` such that `U V(g) = P(g) U`. `(ρK, dρ)` is the
  Harish-Chandra module of `V`, `I` a bounded operator with `I V(g) = V(θ g) I` and `I² = 1`,
  and `IK` its restriction to the Harish-Chandra space.
- **The claim.** Let `e` be the twisted Euler–Poincaré number
  `ep(θ, V ⊗ F; IK ⊗ θ_FK) = ∑_q (-1)^q tr(T_q | H^q(𝔤, K; V ⊗ F))`
  (`R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (IK ⊗ θ_FK) e`, with `T_q` induced by
  `c ↦ (IK ⊗ θ_FK) ∘ c ∘ Λ^q dθ`). If `P` has the infinitesimal character of highest weight
  `wt = (-w₀κ, κ)` (`baseChangeWeight κ`), then `e = 2^n` or `e = -2^n`; otherwise `e = 0`.

The weight `wt` is the highest weight of the dual of `F`: the dual of an irreducible
representation of highest weight `λ` has highest weight `-w₀λ`, and `-w₀` takes
`(κ, -w₀κ)` to `(-w₀κ, κ)`. The sign of `e` depends on the choices of `I` and of `θ_F`, each
unique up to sign; it is not stated. The Hilbert representation `V` lets the statement apply
to the Harish-Chandra modules of the Library's `HilbertRepresentation`s, the class of
representations in the Lefschetz identity of `TwistedEulerPoincareFunctionStatement`; for
`P` itself one takes `V = ⟨P.Space, P.action, P.continuous_action⟩` and `U` the identity.

## Sources

- Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §3.2, printed pp. 110–111. On printed
  p. 110, `θ_ξ` intertwines `ξ` with `ξ ∘ θ` and `I_θ` intertwines `π` with `π ∘ θ`, both of
  square `1`. `θ` acts on the cochains `λ ∈ Hom_K(Λ^i 𝔭, π ⊗ ξ)` by
  `θλ(X) = (I_θ ⊗ θ_ξ)(λ(θX))`, which induces an involution of the cohomology, and
  `ep(θ; π ⊗ ξ) = ∑ (-1)^i trace(θ | H^i(𝔤, K; π ⊗ ξ))`. Proposition 3.5 and its proof, on
  printed p. 111: `G = GL(n, ℂ)` with `θ` the involution attached to any unitary group,
  preserving `K = U(n)`, and `π` the tempered representation with regular algebraic
  parameter of (3.3)–(3.6), `θ`-stable, with `H^*(𝔤, K; π ⊗ ξ) ≠ 0`. Then (3.11):
  `ep(θ; π ⊗ ξ) = ε 2^{n-1}`, `ε = ±1`, for the cohomology of the quotient `𝔤̃ = 𝔤 / 𝔷` by the
  split centre `𝔷`. Replacing `𝔤̃` by `𝔤` introduces, by the Künneth formula, a factor
  `ℂ` in degree `0` plus `ℂ` in degree `1`, on which `θ` acts by `+1` and `-1`. So (3.12):
  `ep(θ; π ⊗ ξ) = ε 2^n`, `ε = ±1`, for the cohomology of `(𝔤, K)`.
- Borel–Wallach, *Continuous cohomology, discrete subgroups, and representations of
  reductive groups*, 2nd ed. (2000), §I.4, printed p. 15. By Theorem 4.1, for
  `(𝔤, 𝔨)`-modules `U`, `V` with distinct infinitesimal characters, `Ext^q(U, V) = 0` for
  all `q`. By Corollary 4.2, for finite-dimensional `U` with `χ_{U*} ≠ χ_V`,
  `H^q(𝔤, 𝔨; U ⊗ V) = 0` for all `q`.
- Clozel 1991, proof of Proposition 3.5, printed pp. 111–113. On printed p. 111,
  `𝔤 = 𝔤₀ × 𝔤₀` with the first factor the holomorphic tangent space, `𝔥` the complexified
  diagonal Cartan subalgebra, and `𝔮 = 𝔥 ⊕ 𝔫 = 𝔟₀ × ᵗ𝔟₀` (upper triangular times lower
  triangular), a `θ`-stable Borel subalgebra. On printed p. 112, `ρ(𝔫)` is the character
  `((z/z̄)^{(n-1)/2}, (z/z̄)^{(n-3)/2}, …, (z/z̄)^{(1-n)/2})` of the diagonal torus `H`, and
  for `π` unitarily induced from `χ`, (3.13): `π ≅ A_𝔮(λ)` with `λ = χ ρ(𝔫)⁻¹` (Vogan–Zuckerman,
  Theorem 6.16), and (3.14): `H^i(𝔤, K; A_𝔮(λ) ⊗ ξ) ≅ Hom(Λ^{i-R}(𝔥 ∩ 𝔭), ℂ)`,
  `R = n(n-1)/2`. On printed p. 113, (3.15):
  `Ext^p_{𝔥, K_H}(H⁰(𝔫, ξ̃), ℂ_λ) = Ext^{p+R}(ξ̃, A_𝔮(λ))`, `ξ̃` the dual of `ξ`, with
  `H⁰(𝔫, ξ̃) ≅ ℂ_λ`; `θ` acts by `(-1)^{i-R}` on `Λ^{i-R}(𝔥 ∩ 𝔭)` and by a sign `ε` on
  `H⁰(𝔫, ξ̃)`, which gives `ep(θ, A_𝔮(λ) ⊗ ξ) = ∑_i ε (n choose i) (-1)^R = ε (-1)^R 2^n`.
- Wallach, *Real reductive groups I*, Academic Press (1988), 0.5.2, printed p. 11 (Dixmier's
  lemma): if a set `S` of endomorphisms acts irreducibly on a vector space of countable
  dimension, every endomorphism commuting with `S` is a scalar. In 0.5.3 (printed p. 11)
  the lemma is applied to irreducible `𝔤`-modules. Theorem 3.4.10 (printed p. 85): an
  irreducible unitary representation is admissible; its `K`-finite vectors are analytic
  (3.4.9). Theorem 3.4.11 (printed pp. 85–86): a unitary representation is irreducible if and
  only if its Harish-Chandra module is irreducible.

## Derivation

- **Identification of the data.** `V` and `P` are isomorphic representations, so their
  Harish-Chandra modules are isomorphic `(𝔤, K)`-modules, and `U I U⁻¹` is an intertwiner of
  `P` with `P ∘ θ`. Twisted Euler–Poincaré numbers are invariant under such isomorphisms. The
  complexified real Lie algebra `ℂ ⊗_ℝ 𝔤𝔩_n(ℂ)` is identified with
  `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` by `z ⊗ X ↦ z (X, X̄)` (`complexification`). Through this
  identification, the actions `dρ` and `dF` correspond to the differentiated actions `P.lie`
  and `ξ`, since both are derivatives along curves. The `K`-finite vectors of the unitary
  irreducible `P` are smooth (Wallach 1988, 3.4.9–3.4.10). Thus the Harish-Chandra space is the
  space of `U(n)`-finite vectors on which `P.lie` acts. The operator `T_q` of
  `HasTwistedEulerPoincare` with `L = dθ` and `A = IK ⊗ θ_FK` is Clozel's involution
  `λ ↦ θλ`: the Library's `IsTwistedCohomologyOperator` sends the class of `c` to that of
  `A ∘ c ∘ Λ^q dθ`. The class of `H^*(𝔤, K; ·)` is that of Clozel and Borel–Wallach, with
  the full complexified Lie algebra `𝔤` (including the split centre) and `K = U(n)`.
- **The value `±2^n`.** The derivation adapts Clozel's local calculation (printed
  pp. 111–113) to the coefficient `F` of highest weight `(κ, -w₀κ)`; the coefficient is
  matched with Clozel's `ξ` through (3.13)–(3.15), not through (3.6)–(3.7). Characters of
  the diagonal torus `H` are written `z ↦ ∏_k z_k^{a_k} z̄_k^{b_k}`, the weight `(a, b)` of
  `𝔥 = 𝔥₀ × 𝔥₀`, holomorphic factor first, as in `complexification`.
  1. *The highest line of `F*`.* `F*` has highest weight `wt = (-w₀κ, κ)` for the upper
     triangular Borel subalgebra in both factors. For Clozel's `θ`-stable Borel subalgebra
     `𝔮 = 𝔟₀ × ᵗ𝔟₀` the highest line of `F*` has weight `-w₀κ` in the first factor and the
     lowest weight `w₀κ` (`k ↦ κ(n-1-k)`) of the second factor, so `H⁰(𝔫, F*)` is the
     character `λ_k(z) = (z̄/z)^{κ(n-1-k)}`.
  2. *The inducing character.* Put `χ = λ ρ(𝔫)`, so `λ = χ ρ(𝔫)⁻¹` as in (3.13):
     `χ_k(z) = z^{x_k} z̄^{-x_k}` with `x_k = -κ(n-1-k) + (n-1)/2 - k`, a unitary character
     with `p_k = x_k - (n-1)/2` strictly decreasing and `p_k + q_k = 1 - n` as in (3.3)–(3.5).
     The unitary induction `Ind χ` has the infinitesimal character with Harish-Chandra
     parameter `(x, -x)`. Up to order, `x` is `-w₀κ + ρ_n` and `-x` is `κ + ρ_n`,
     `ρ_n = ((n-1)/2 - k)_k`, so this is the infinitesimal character of highest weight `wt`.
     If `P` has this infinitesimal character, then `P` is unitarily equivalent to `Ind χ`
     (`ComplexRegularUnitaryStatement` (2); `Ind χ` is unitary irreducible with this
     character, Badulescu–Renard 2010, Theorem 7.2).
  3. *The cohomology.* By (3.13), `P ≅ A_𝔮(λ)`, and `H⁰(𝔫, F*) ≅ ℂ_λ` by step 1. This is the
     input of (3.15) with `ξ = F` and `ξ̃ = F*`. So (3.14)–(3.15) and the computation on
     printed p. 113 apply. They give `H^*(𝔤, K; P ⊗ F) ≅ Hom(Λ^{*-R}(𝔥 ∩ 𝔭), ℂ)`, of total
     dimension `2^n`, and `ep = ε (-1)^R 2^n` with `ε = ±1`. The value is `e = 2^n` or
     `e = -2^n`. `θ` is attached to the unitary group of the Hermitian form `J`, so it agrees
     with the conjugation with respect to `U(n)` up to an inner automorphism, which acts
     trivially on the cohomology (printed p. 111). `P` is `θ`-stable
     (`ComplexRegularUnitaryStatement` (3)). Clozel's `θ_ξ` and `I_θ` are any intertwiners of
     square `1`, as are `θ_F` and `I`. A different `I` or `θ_F` changes only the sign.
  4. *Comparison with (3.6)–(3.7).* For the characters `χ` of step 2, the pair
     `(m_ι, m_ῑ)` printed in (3.6)–(3.7) is `(-w₀κ, κ) = wt`, the highest weight of `F*`, not
     of `F`. For `n = 1` and `κ(0) = 1`, `P` is the character `z̄/z`, the printed pair gives
     `z̄/z`, and `F` is `z/z̄`. Then `P ⊗ F` is trivial and has nonzero cohomology. `P ⊗ F*`
     restricts to `z ↦ z^{-4}` on `U(1)` and has none. In the convention `H^*(𝔤, K; P ⊗ F)` of
     the Lean statement, the coefficient with nonzero cohomology is the one whose dual has
     the infinitesimal character of `P` (Borel–Wallach, Corollary I.4.2). That is `F`, and
     step 3 uses only (3.13)–(3.15).
- **The vanishing.** Let `P` not have the infinitesimal character of `wt`. `P` is admissible
  and its Harish-Chandra module is irreducible (Wallach 1988, Theorems 3.4.10 and 3.4.11),
  hence of countable dimension, and the centre of
  the enveloping algebra acts on it by scalars (Dixmier's lemma, Wallach 1988, 0.5.2, for the
  set of operators given by `U(𝔤)` and `K`).
  Its infinitesimal character `χ_V` differs from `χ_wt`, which is the infinitesimal character
  `χ_{F*}` of the dual of `F`. By Borel–Wallach, Corollary I.4.2,
  `H^q(𝔤, 𝔨; F ⊗ V_K) = 0` for all `q`. Since `K = U(n)` is connected, this is the
  cohomology of `(𝔤, K)`. Every `T_q` is then an operator on the zero space, and `e = 0`.

## Use

S11.4 is one of the inputs of `HasTwistedTracesOfWeight` in the derivation of
`Langlands.Shimura.ClozelRealPlace.NoncompactPlacePair` and `CompactPlacePair` (design note,
§5.5–5.6). For a unitary irreducible `Π` and an intertwiner `A = a I` (`a ≠ 0`, `I² = 1`,
`TwistedIntertwinerScalarStatement`), the Lefschetz function `φ` of
`TwistedEulerPoincareFunctionStatement` has
`tr(Π(φ) A) = a · ep(θ, Π ⊗ F; I, θ_F)`. By S11.4 this is `±2^n a ≠ 0` when `Π` has the
infinitesimal character of `wt`, and `0` otherwise. `TwistedPseudoCoefficientStatement`
(S11.5) normalizes `φ` by the value `±2^n`.
