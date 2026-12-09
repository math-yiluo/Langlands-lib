# Regularity of Harish-Chandra's invariant integral

Module `Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement`,
namespace `Langlands.RealReductive`. Let `R : RealReductiveGroup 𝔸 G` be a linear real
reductive group (module `Langlands.Representation.RealReductive.Basic`) with Lie algebra
`𝔤 = R.lieAlgebra` and `⁰G = R.zeroGroup`. The module uses:

- from `Langlands.Representation.RealReductive.InvariantIntegral`: the root spaces and root
  characters `ξ_α = R.cartanRootCharacter 𝔥 α` of a Lie subalgebra `𝔥`, the predicates
  `IsImaginaryCartanRoot`, `IsRealCartanRoot` and `IsCartanPositiveSystem`, the ρ-cover
  `H̃ = R.rhoCover 𝔥 P ≤ H × ℂˣ` of a finite set `P` of functionals, the identification
  `R.rhoCoverTransfer 𝔥 P P'` of covers, and the invariant integral
  `F_f^P = R.invariantIntegral 𝔥 P ν f : H̃ → ℂ`;
- from `Langlands.Representation.RealReductive.Schwartz`: the Lie algebra
  `R.zeroGroupLieAlgebra` of `⁰G` and its exponential `R.zeroGroupExp`, the Harish-Chandra
  Schwartz space `R.schwartzSpace d` and its seminorms `schwartzDerivativeSeminorm`;
- `R.cartanLength` (`σ`) and `R.IwasawaCoordinates` of
  `Langlands.Representation.RealReductive.SphericalFunction`; `R.cartanSubgroup 𝔥` (the
  centralizer of `𝔥` in `⁰G`), `R.IsThetaStableCartan` of
  `Langlands.Representation.RealReductive.Cartan`; `R.IsConnectedRealPoints` of
  `Langlands.Representation.RealReductive.InnerType`; `centralizingOrbitFunction` of
  `Langlands.Representation.RealReductive.WeylIntegrationStatement`; and the compatible
  quotient measures `IsCompatible` of `Langlands.QuotientIntegration`.

The proposition `InvariantIntegralRegularityStatement` is the item S14.3 of the design note
`notes/representation/real-reductive-groups-design.md` (work package WP14). The module
states it and does not prove it. It also defines the calculus on `H̃` and the sets and signs
that the statement needs. The same cover calculus expresses the extension in item S14.4 of
the design note.

## Calculus on the ρ-cover

Throughout, `𝔥` is a Lie subalgebra of `𝔤`, `H = R.cartanSubgroup 𝔥` and `P` is a finite set
of `ℝ`-linear maps `𝔥 → ℂ`. The space `𝔸` carries the normed structure `moduleNormedRing`
(any two norms on the finite-dimensional `𝔸` give the same smooth structure). The
definitions make sense for every Lie subalgebra `𝔥`, but the geometric descriptions below
(the Lie algebra of `H`, the lifted curve in `H̃`, the invariant differential operators) use
the hypotheses of the statement: `𝔥` a θ-stable Cartan subalgebra, `P` a positive system and
connected real points. Without them they can fail: in `SL₂(ℝ)` with `𝔥 = 0` the group `H` is
all of `SL₂(ℝ)` while the intersection below is `0`, and with `𝔥 = 𝔰𝔩₂` the group `H` is the
centre, which does not contain the exponentials of the diagonal elements.

- `R.cartanInclusion 𝔥 : 𝔥 →ₗ[ℝ] 𝔸`, the inclusion `𝔥 → 𝔤 → 𝔸`, and
  `cartanInclusion_injective`.
- `R.cartanZeroLieAlgebra 𝔥 : Submodule ℝ 𝔸`, the intersection `𝔥 ∩ ⁰𝔤` of (the image of)
  `𝔥` with `R.zeroGroupLieAlgebra`. For an arbitrary `𝔥` it is just this intersection. When
  `𝔥` is a Cartan subalgebra it is the Lie algebra of `H`: `H` lies in `⁰G`, and its Lie
  algebra is the part in `⁰𝔤` of the centralizer `𝔥` of the Cartan subalgebra. It can be
  smaller than `𝔥`: for the diagonal Cartan subalgebra of `GL₂(ℝ)` it is the trace-zero line.
- `R.cartanZeroToCartan 𝔥`, the same element viewed in `𝔥`, and
  `R.cartanZeroExp 𝔥 Y = R.zeroGroupExp Y ∈ ⁰G`.
- `R.rhoFunctional 𝔥 P = ½ ∑_{α ∈ P} α`, the half sum `ρ`.
- `R.rhoCoverCurve 𝔥 P x Y = (h exp Y, z e^{ρ(Y)}) ∈ ⁰G × ℂ` for `x = (h, z) ∈ H × ℂˣ` and
  `Y ∈ 𝔥 ∩ ⁰𝔤`. Let `𝔥` be a θ-stable Cartan subalgebra. Then `exp Y ∈ H`, and for a root
  `α`, `Ad(exp Y) = e^{ad Y}` acts on the root space `𝔤_α` by `e^{α(Y)}`, so
  `ξ_α(exp Y) = e^{α(Y)}` and `ξ_{2ρ}(h exp Y) = (z e^{ρ(Y)})²` when `z² = ξ_{2ρ}(h)`. Hence
  when `P` consists of roots and `x ∈ H̃` the curve lies in `H̃`: it is the lift `x · exp~(Y)`
  of the exponential to the cover, and near `Y = 0` it is a chart of `H̃` at `x`, as
  `𝔥 ∩ ⁰𝔤` is the Lie algebra of `H` and `H̃ → H` is a double cover.
- `R.rhoCoverExtend 𝔥 P F : ⁰G × ℂ → ℂ`, the extension by zero of `F : H̃ → ℂ` through the
  injective map `(h, z) ↦ (h, z)`.
- `R.IsRhoCoverSmoothOn 𝔥 P U F`: for every `x ∈ U`, `Y ↦ F(x · exp~ Y)` is `C^∞` at `Y = 0`
  (`ContDiffAt ℝ ∞`). On an open `U` this is smoothness of `F` on `U` for the Lie group
  structure of `H̃` (for a θ-stable Cartan subalgebra and a positive system).
- `R.rhoCoverDerivative 𝔥 P Y F x = d/dt F(x · exp~(tY))|_{t=0}` (Mathlib's `deriv`, which
  is `0` where the derivative does not exist), and `R.rhoCoverIteratedDerivative 𝔥 P word F`,
  the composite `∂(Y₁) ⋯ ∂(Y_k) F` for a word `[Y₁, …, Y_k]`. For a Cartan subalgebra `𝔥`
  under connected real points `H` is abelian (item S14.1 (b) of the design note), so these
  are the invariant differential operators on `H`, and the words span
  `U((𝔥 ∩ ⁰𝔤)_ℂ) = S((𝔥 ∩ ⁰𝔤)_ℂ)` over `ℂ`. The sources write `∂(u)`, `u ∈ S(𝔥_ℂ)`, for a
  Cartan subgroup of `G`; for `H ≤ ⁰G` the directions of `𝔥` outside `⁰𝔤` do not occur.
- `R.rhoCoverSchwartzSeminorm 𝔥 P U word r F = sup_{x = (h, z) ∈ U} (1 + σ(h))^r |∂(u) F(x)|`
  in `[0, ∞]`, `σ = R.cartanLength`.

## Walls and signs

- `R.IsCompactImaginaryCartanRoot 𝔥 α`, `R.IsNoncompactImaginaryCartanRoot 𝔥 α`: `α` is an
  imaginary root and its root space lies in the complex span of `1 ⊗ 𝔨`
  (`R.realKAlgebra`), resp. of `1 ⊗ 𝔭` (`R.pSpace`), in `𝔤_ℂ`. For θ-stable `𝔥` and
  imaginary `α`, `θ` preserves the one-dimensional `𝔤_α`, so it lies in `𝔨_ℂ` or in `𝔭_ℂ`;
  correspondingly the real form of the three-dimensional subalgebra built from `±α` is
  `𝔰𝔲(2)` or `𝔰𝔩(2, ℝ)`, which is how Knapp and Bouaziz define compact and noncompact
  imaginary roots.
- `R.rhoCoverRegularSet 𝔥 P`: the `(h, z) ∈ H̃` with `ξ_α(h) ≠ 1` for all `α ∈ P`. For a
  positive system `P` this is `D(h) ≠ 0` (as `ξ_{−α} = ξ_α⁻¹`), the regular points.
- `R.rhoCoverImaginaryRegularSet 𝔥 P`, the set `H̃''`: `ξ_α(h) ≠ 1` for every imaginary
  `α ∈ P`.
- `R.rhoCoverNoncompactRegularSet 𝔥 P`, the set `H̃_{In-reg}`: `ξ_α(h) ≠ 1` for every
  noncompact imaginary `α ∈ P`.
- `R.IsConjugatePositiveSystem 𝔥 g P P'` for `g ∈ ⁰G`: `α ∈ P'` exactly when there is `β ∈ P`
  with `α(Y) = β(Y')` whenever `Y = Ad(g) Y'` in `𝔤`. When `Ad(g)` preserves `𝔥` (for `g` in
  the normalizer of `H`, see below) this says `P' = g·P = {β ∘ Ad(g)⁻¹ : β ∈ P}`.
- `R.imaginarySignature 𝔥 P P' = (−1)^{n_I}`, `n_I` the number of imaginary roots in
  `P' \ P`; for `P' = g·P` this is the imaginary signature `ε_I(g)`.
- `R.realComplexSign 𝔥 P P' h = (−1)^{n_C} ∏_{α} sign Re ξ_α(h)`, `n_C` the number of roots in
  `P' \ P` that are neither real nor imaginary, the product over the real roots in `P' \ P`.
  For a real root `ξ_α(h)` is real and nonzero, so the factor is `sign ξ_α(h) = ±1`.

## The statement

`InvariantIntegralRegularityStatement` says: for every `R` with connected real points, every
θ-stable Cartan subalgebra `𝔥` with `H = R.cartanSubgroup 𝔥`, every positive system `P`,
Iwasawa coordinates `d`, Haar measures `μ` on `⁰G` and `μH` on `H` and every `ν` on `H\⁰G`
compatible with them, writing `F_f = R.invariantIntegral 𝔥 P ν f`:

1. (a) for `f ∈ 𝒞(⁰G)` and every regular `x = (h, z)`, the orbit integrand
   `centralizingOrbitFunction H h f` (that is `H x ↦ f(x⁻¹ h x)`) is `ν`-integrable;
2. (a) for `f ∈ 𝒞(⁰G)` there is `E : H̃ → ℂ`, smooth on `H̃''`, equal to `F_f` at the regular
   points;
3. (a) for every word `u` and `r ≥ 0` there are `C ≥ 0` and finitely many Schwartz seminorms
   `schwartzDerivativeSeminorm d (left i) (right i) (s i)` such that every `E` as in 2, for
   every `f ∈ 𝒞(⁰G)`, satisfies
   `sup_{H̃''} (1 + σ)^r |∂(u) E| ≤ C ∑_i schwartzDerivativeSeminorm d (left i) (right i) (s i) f`;
4. (b) if `f ∈ 𝒞(⁰G)` has compact support, so has `F_f` on `H̃`;
5. (c) for `f ∈ 𝒞(⁰G)` there is `E : H̃ → ℂ`, smooth on `H̃_{In-reg}`, equal to `F_f` at the
   regular points;
6. (c) for `g ∈ H` and `P'` with `IsConjugatePositiveSystem 𝔥 g P P'`,
   `imaginarySignature 𝔥 P P' = 1`;
7. (c) for `g` in the normalizer of `H` in `⁰G` and `P'` with
   `IsConjugatePositiveSystem 𝔥 g P P'`:
   - for all positive systems `Q` and `Q'` with `IsConjugatePositiveSystem 𝔥 g Q Q'`,
     `imaginarySignature 𝔥 Q Q' = imaginarySignature 𝔥 P P'` (`ε_I(g)` does not depend on
     the positive system);
   - for `f ∈ 𝒞(⁰G)` and `x = (h, z)` in the ρ-cover of `P'`,
     `F_f^P(g⁻¹ h g, z) = F_f^{P'}(h, z)` (the left side through `rhoCoverExtend`), and
     `F_f^{P'}(x) = ε_I(g) · ε_{RC}(h) · F_f^P(x')`, `x' = rhoCoverTransfer 𝔥 P' P x`,
     `ε_{RC} = realComplexSign 𝔥 P P'`.

### Reading of the encoding

- The design note's `F_f^H` is `F_f` on the regular points; the Lean function is defined on
  all of `H̃` and is `0` at singular points (page of
  `Langlands.Representation.RealReductive.InvariantIntegral`). Every extension statement is
  therefore "there is `E`, agreeing with `F_f` at the regular points, with the property", and
  the Schwartz bound of item 3 is stated for every such `E`. The regular points are dense in
  `H̃''` and in `H̃_{In-reg}` (on each component `h exp(𝔥 ∩ ⁰𝔤)` of `H`, the function
  `1 − ξ_α(h exp Y) = 1 − ξ_α(h) e^{α(Y)}` is a nonzero real-analytic function of `Y`), so
  such an `E` is unique on these open sets and item 3 bounds the extension of item 2.
- Item 3 with item 2 says that the extension lies in the Schwartz space `𝒞(H̃'')` and that
  `f ↦ F_f` is continuous from `𝒞(⁰G)`, whose topology is given by the seminorms
  `schwartzDerivativeSeminorm d left right r`, `r ≥ 0` (module
  `Langlands.Representation.RealReductive.Schwartz`), to `𝒞(H̃'')`: a linear map between
  spaces with seminorm topologies is continuous when each target seminorm is bounded by a
  constant times a finite sum of source seminorms. The constant may depend on `ν`.
- The weight is `1 + σ(h)` with `σ = R.cartanLength` (`σ(g) = ‖X‖`, a Euclidean norm of the
  `𝔭`-component `X` of the Cartan decomposition of `g`), where Wallach writes `1 + log ‖h‖`. By Wallach 2.A.2.1, printed pp. 70–71,
  `‖k₁ exp(tX) k₂‖ = ‖exp X‖^t` for `t ≥ 0`, so `log ‖k exp X‖` is positive and positively
  homogeneous of degree one in `X ∈ 𝔭 \ 0`, hence between two positive multiples of `‖X‖`.
  The two weights are thus bounded by constant multiples of each other and define the same
  Schwartz space.
- `H̃''` is defined by the imaginary roots of `P`, as in the design note. As `P` contains
  one root of each pair `±α`, the condition over `P` is the condition over all imaginary
  roots. Wallach describes the set through a cuspidal parabolic pair `MAN` with
  `MA = Z_G(A)`, `A = exp 𝔞`, `𝔞 = 𝔥 ∩ 𝔭`, by the roots of `(𝔪_ℂ, 𝔱_ℂ)`. By restriction
  to `𝔱` these are the roots of `(𝔤_ℂ, 𝔥_ℂ)` vanishing on `𝔞`, and as roots are real on
  `𝔞` and imaginary on `𝔱 = 𝔥 ∩ 𝔨`, those are exactly the imaginary roots.
- Item 7 is the normalizer relation in the form of the design note: the natural point
  `(g⁻¹ h g, z)` of one cover, and the identification of covers of the item D14.2 for the
  sign. Together the two equations give
  `F_f^P(g⁻¹ h g, z ξ_{ρ'−ρ}(h)) = ε_I(g) ε_{RC}(h) F_f^P(h, z)` for `(h, z)` in the cover of
  `P`, where `ρ'` is the half sum of `P'` and `ξ_{ρ'−ρ}(h) = ∏_{α ∈ P' \ P} ξ_α(h)`. This is
  Bouaziz's relation (*) (see *Sources and comparison*) in the normalization of D14.2:
  - Let `P` be a positive system whose nonimaginary roots are closed under complex
    conjugation relative to `𝔤`, and `Ψ` the set of its imaginary roots. At a regular `h`
    the real and complex factors of `ε_R Δ` multiply to their absolute value (conjugate
    roots give conjugate factors, and `ε_R` is the sign of the real ones), and
    `|ε_R Δ| = |D|^{1/2}` (page of `InvariantIntegral`). Hence, with corresponding
    quotient measures, `F_f^P(h, z) = (z/|z|) b_Ψ(h) ψ_H(h)` with `ψ_H = |D|^{1/2}` times
    the orbital integral.
  - Insert this on both sides of (*), at `(g⁻¹ h g, z ξ_{ρ'−ρ}(h))` and at `(h, z)`. An
    imaginary root has `|ξ_α| = 1` on `H`, so the phase of `ξ_{ρ'−ρ}(h)` is
    `ξ_{g·ρ_Ψ−ρ_Ψ}(h)` (the product over the imaginary roots in `P' \ P`) times the phase of
    the product of `ξ_β(h)` over the nonimaginary `β ∈ P' \ P`. The first factor cancels
    Bouaziz's character `ξ_{ρ_Ψ−g·ρ_Ψ}(h)`. In the second, `P'` is again closed under
    conjugation, so the complex roots in `P' \ P` come in conjugate pairs with positive
    product `|ξ_β(h)|²` (and their number is even), and each real root contributes
    `sign ξ_β(h)`: the second factor is `ε_{RC}(h)`. This gives the displayed formula for
    such `P`.
  - The transfer between positive systems (item 7, second equation, and *Notes for a
    proof*) carries the formula to every positive system.
- The statement does not say that `ε_I` is a homomorphism on the normalizer (Bouaziz states
  this), and it gives no formula for the value of the extension on the walls.

## Sources and comparison

- Wallach, *Real Reductive Groups I* (1988), 7.4.10, printed p. 250: for open `U ⊆ H`,
  `𝒞(U)` is the space of smooth `g` on `U` with
  `q_{p,r,U}(g) = sup_{h ∈ U} (1 + log ‖h‖)^r |p g(h)| < ∞`, `p ∈ U(𝔥_ℂ)`;
  `H'' = {h ∈ H : h^α ≠ 1 for all α ∈ Φ(𝔪_F, 𝔥_ℂ)}`; Theorem: (i) for `f ∈ C_c^∞(G)` the
  integral defining `F_f^H` converges absolutely for `h ∈ H''` and defines an element of
  `𝒞(H'')`; (ii) `f ↦ F_f^H` extends to a continuous map `𝒞(G) → 𝒞(H'')`. 7.4.8, printed
  pp. 248–249, defines `F_f^H` (with the integrality assumption on `ρ` that the ρ-cover
  removes; comparison on the page of `InvariantIntegral`, valid for a positive system whose
  nonimaginary roots are closed under complex conjugation, as 7.4.8 assumes); 7.4.10 (2),
  printed p. 249, is the reduction `F_f^H(ta) = F_{u_a}^T(t)` to the compact Cartan subgroup
  `T` of `⁰M`, with `u_a(m) = (f̄)^P(ma) = a^{−ρ_N} ∫_N f̄(n m a) dn` (`ρ_N` the half sum of
  the roots of `𝔞` on `𝔫`, with multiplicity) the constant term
  (7.2.1, printed p. 231) of the average `f̄(x) = ∫_K f(k x k⁻¹) dk` over `K`-conjugation
  (7.4.4 (1), printed p. 245). The average is needed: the constant term of `f` itself
  vanishes on `MA` when `f` is supported off the parabolic, while the orbital integrals of
  `f` need not. Knapp 1986, Lemma 10.17, printed p. 351, is the parallel formula.
  In the normalization of `InvariantIntegral` this reduction holds up to a factor of modulus
  one that is locally constant on `T` and can differ from `1` when `T` is disconnected (see
  *Notes for a proof*). The proof of the Theorem on p. 250 obtains the values at the
  singular points of `H''` from this reduced expression, normalized as in 7.4.8. Theorem
  7.4.6, printed p. 247, is the case of compact `H`. Printed page = PDF page − 20.
- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
  §17, Theorem 5, p. 32: `sup_{a ∈ A'} |Δ(a)| ∫_{G*} Ξ(a^{x*}) (1 + σ(a^{x*}))^{−r} dx* < ∞`
  for suitable `r`; as `|f| ≤ c Ξ (1 + σ)^{−r}` for `f ∈ 𝒞(G)`, this gives item 1, absolute
  convergence at every regular point. Harish-Chandra states it for an acceptable connected
  semisimple group `G`; `⁰G` may be disconnected here (connected real points means the
  real points of a Zariski-connected group, such as `PGL₂(ℝ)`). For the general case the
  design note (S14.3, *Route*) derives the absolute convergence at each regular `h` from
  Wallach's continuity (7.4.10 (ii)) by monotone convergence, applied to compactly
  supported smoothings of the majorant `Ξ (1 + σ)^{−r}`.
- Knapp, *Representation Theory of Semisimple Groups* (1986), §XI.6, printed pp. 407–410:
  Proposition 11.7, printed p. 408 (for `f ∈ C_c^∞(G)`, `F_f^T` is smooth on the regular set
  and vanishes outside a bounded subset of `T`; this is item 4), with the reduction (11.42)
  to `MA` by Lemma 10.17; printed p. 409, compact and noncompact imaginary roots, and
  Proposition 11.8 (for `f ∈ C_c^∞(G)`, `F_f^T` extends to a smooth function on the set where
  `ξ_α(h) ≠ 1` for every noncompact imaginary root, which Knapp calls `T''`; this is item 5
  for compactly supported `f`). Knapp's `T''` is the set `H̃_{In-reg}` here, not Wallach's
  `H''`. Knapp assumes that half the sum of the positive roots is analytically integral.
  Printed page = PDF page − 14 (a scanned book).
- Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs*, Ann. Sci. ENS 27 (1994),
  §3.1, printed p. 579: the normalized orbital integral
  `J_G(φ)(γ) = |det(1 − Ad(γ⁻¹))_{𝔤/𝔥}|^{1/2} ∫_{G/Z(G, γH⁰)} φ(g γ g⁻¹) dġ`, that is
  `|D|^{1/2}` times the orbital integral; §3.2, printed pp. 579–580: for a positive system
  `Ψ` of the imaginary roots, `b_Ψ(h) = ∏_{α ∈ Ψ} (1 − ξ_α(h⁻¹))/|1 − ξ_α(h⁻¹)|` on `H_reg`,
  `ψ_H` the restriction of an invariant function `ψ` to `H_reg`, `H_{In-reg}`, compact and
  noncompact imaginary roots via `𝔰_α ∩ 𝔤 ≅ 𝔰𝔲(2)` or `𝔰𝔩(2, ℝ)`, and the conditions I1
  (bounded derivatives on compact subsets of the regular set), I2 (smooth extension of
  `b_Ψ ψ_H` to `H_{In-reg}`), I3 (jump relations), I4 (compact support), satisfied by the
  orbital integrals of `C_c^∞` functions; §3.3, printed p. 581: a homomorphism
  `ε_I : N(G, 𝔥) → {±1}`, the imaginary signature, independent of `Ψ` and trivial on `H`,
  with (*) `b_Ψ(g⁻¹ h g) = ε_I(g) ξ_{ρ_Ψ − g·ρ_Ψ}(h) b_Ψ(h)` for `h ∈ H_reg`, `ρ_Ψ` the half
  sum of `Ψ`. As `ψ_H(g⁻¹ h g) = ψ_H(h)` for an invariant `ψ`, the same relation holds for
  `b_Ψ ψ_H`. For example, for `SU(2)`, `Ψ = {α}` and `g` a Weyl reflection, the two values
  of `b_Ψ` differ by `−ξ_α(h)`. Bouaziz multiplies `|D|^{1/2}` by a phase for the imaginary
  roots only, so the real and complex roots enter through absolute values and `ε_{RC}` does
  not occur in his relation; *Reading of the encoding* explains how (*) corresponds to
  item 7. Printed
  page = PDF page + 571.

### Scope

The design note states S14.3 for connected real points and θ-stable `H`; the Lean statement
has these hypotheses, a positive system `P` and a compatible quotient measure `ν`. Every
Cartan subgroup is conjugate to a θ-stable one (item S14.1), so nothing is lost. Items 4 and
5 for Schwartz `f` with compact support are the `C_c^∞` statements of Knapp and Bouaziz, a
compactly supported element of `𝒞(⁰G)` being smooth with compact support. Item 5 for general
`f ∈ 𝒞(⁰G)` combines Wallach's continuity (item 3) with the compactly supported case.

## Notes for a proof

- **Item 7, first equation.** For `g` in the normalizer of `H`, `Ad(g)` preserves `𝔥`:
  it preserves the Lie algebra `𝔥 ∩ ⁰𝔤` of `H`, and the rest of `𝔥` is the split part of the
  centre of `𝔤`, fixed by `Ad(⁰G)` under connected real points. `Ad(g)` maps `𝔤_α` onto
  `𝔤_{g·α}`, so `ξ_α(g⁻¹ h g) = ξ_{g·α}(h)`, `g·α` is real or imaginary with `α`, and the
  factors `ε_R`, `Δ` of `F_f^P` at `(g⁻¹ h g, z)` are those of `F_f^{P'}` at `(h, z)`. The
  orbital integral is unchanged: `H x ↦ H g x` is well defined on `H\⁰G` and multiplies a
  compatible `ν` by the modulus of conjugation by `g` on `H`, which is `1` because some power
  of `g` lies in `H` (the Weyl group is finite, item S14.1).
- **Item 7, second equation.** For `β ∈ P' \ P`, `−β ∈ P \ P'` and `ξ_{−β} = ξ_β⁻¹`.
  With `x' = (h, z ∏_{α ∈ P \ P'} ξ_α(h))`,
  `Δ_P(x') = (−1)^{|P' \ P|} Δ_{P'}(x)`, and for real `β`,
  `1 − ξ_β(h)⁻¹ = −ξ_β(h)⁻¹ (1 − ξ_β(h))`, so `ε_R^{P'} = ε_R^P ∏_{β real} (−sign ξ_β(h))`.
  Collecting signs gives `ε_I ε_{RC}`. This uses only the definitions of D14.2,
  `ξ_{−α} = ξ_α⁻¹` and the reality of `ξ_β` for real `β`. Check on `SL(2, ℝ)` and `GL(2, ℝ)`
  with the split Cartan subgroup: `F^{−α}(h, z') = sign(ξ_α(h)) F^{α}(h, z' ξ_α(h))`.
- **Item 6 and the independence of `ε_I`.** For `g ∈ H`, `Ad(g)` is the identity on `𝔥`, so
  `P' = P`. For the independence: `g` permutes the imaginary roots, the imaginary roots in a
  positive system form a positive system of the imaginary root system `Φ_I`, two such differ
  by an element `u` of `W(Φ_I)`, and if `g` acts as `w τ` with `w ∈ W(Φ_I)` and `τ` preserving
  a positive system, the parity of `n_I` is that of the length of `w` for every choice.
- **Items 1–5, choice of positive system.** First prove them for one positive system `P₀`
  adapted to a cuspidal parabolic `MAN` with `A = exp 𝔞`, `𝔞 = 𝔥 ∩ 𝔭` (the full split
  component, not contained in `⁰G` in general): ordered first by an element of `𝔞`
  positive and regular on the roots of `(MAN, A)`, then by `i𝔱`. Its nonimaginary roots `Σ`
  are closed under complex conjugation relative to `𝔤`, and as `ξ_ᾱ(h)` is the conjugate of
  `ξ_α(h)`, `ε_R Δ` for `P₀` equals Wallach's `Δ_H` of 7.4.8 with `z` for `h^ρ`. This fails
  without that closure: for `SL(2, ℂ)` as a real group with `P = {α, −ᾱ}` and
  `h = diag(e^{iπ/4}, e^{−iπ/4})` the two nonimaginary factors give `2i`, not `2`. For an
  arbitrary `P` the computation of item 7, second equation, gives
  `F_f^P(h, z ∏_{α ∈ P \ P₀} ξ_α(h)) = ± ∏ sign ξ_β(h) · F_f^{P₀}(h, z)`, the product over
  the real roots `β ∈ P \ P₀`. The factor is locally constant of modulus one, and
  `(h, z) ↦ (h, z ∏_{α ∈ P \ P₀} ξ_α(h))` is a diffeomorphism of the ρ-covers over `H`. The
  sets of items 3 and 5 are defined by imaginary roots only, so items 1–5 pass from `P₀`
  to `P`.
- **Items 1–5, reduction to `⁰M`.** Follow Wallach 7.4.10: 7.4.8 (2), Lemma 7.4.9 and
  7.4.10 (1) give `F_f^{P₀}(ta, z) = c ζ F_{u_a}^T(t, z_M)` for `h = ta ∈ H` with
  `t ∈ T = H ∩ K` and `a ∈ A_H = exp(𝔥 ∩ 𝔭 ∩ ⁰𝔤) = A ∩ ⁰G`, with `u_a` built from the `K`-average `f̄` as in *Sources and comparison* (7.4.8 (2)
  integrates over `K`), `F_{u_a}^T` the invariant integral of the compact Cartan subgroup
  `T` of `⁰M` at `(t, z_M)`, `z_M² = ξ_{2ρ_M}(t)` for the half sum `ρ_M` of the imaginary
  roots in `P₀`, `c > 0`, and `ζ = z/(a^{ρ_N} z_M)`. Then `ζ² = ξ_{2ρ_Σ}(t)` for the half
  sum `ρ_Σ` of `Σ`, which vanishes on `𝔱`, so `ζ` is locally constant of modulus one. Without
  the average the formula fails: for `SL₂(ℝ)`, `h = diag(2, 1/2)` and `f ≥ 0` supported off
  the upper triangular subgroup and positive at `k h k⁻¹`, `k` the rotation through `π/4`,
  the constant term of `f` is `0` on `MA` while the orbital integral at `h` is positive.
  Wallach's 7.4.10 (2)
  omits `ζ`, which is not `1` in general: for `PGL₂(ℝ)`, its diagonal Cartan subgroup and
  `h` the class of `diag(−2, 1)`, `z = ±i√2` and `F_f(h, z) = (3z/2)` times the orbital
  integral, while `F_{u_a}^T(t, z_M) = z_M u_a(t)` with `z_M = ±1` is real for real `f`.
  The factor `ζ` preserves smoothness and the seminorms, so Theorem 7.4.6 and Lemma 7.4.3
  apply as in Wallach, after the finite covering of 7.4.5 that makes `ρ` integral (Knapp
  (11.42) is the same reduction). For compact support and the compact walls follow Knapp's
  Propositions 11.7 and 11.8 and Bouaziz's I2, and for Schwartz `f` the density of
  `C_c^∞(⁰G)` (Wallach 7.1.1) with the bounds of item 3. Item 1 follows from Wallach 7.4.10
  by the monotone-convergence argument of the design note (Harish-Chandra 1966, Theorem 5,
  in the acceptable connected semisimple case).
- **Warnings.** `rhoCoverDerivative` uses `deriv`, so a derivative is `0` where it does not
  exist; the seminorm only sees points of the given set. Item 4 concerns `F_f` itself (with
  value `0` at singular points), not an extension. The quotient measure `ν` is any measure
  compatible with `μ` and `μH`; the constants of item 3 may depend on it.
