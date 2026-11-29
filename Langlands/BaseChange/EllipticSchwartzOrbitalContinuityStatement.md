# Local boundedness and continuity of elliptic orbital integrals of Schwartz functions on GL_n

Lean module: `Langlands.BaseChange.EllipticSchwartzOrbitalContinuityStatement`. The file states
the proposition `EllipticSchwartzOrbitalContinuityStatement.{u}` and does not prove it.

## The statement

Let `F : Type u` be a nonarchimedean local field of characteristic zero, `0 < n`,
`G = GL_n(F)` (`GeneralLinear n F`) with center `Z`, and give `G ⧸ Z` its Borel σ-algebra
(`centralQuotientMeasurableSpace`). For

- every Haar measure `μ` on `G ⧸ Z`,
- every `f : G → ℂ` in the Harish-Chandra Schwartz space
  `HarishChandraSchwartz.schwartzSubmodule (minorSphericalWeight F n) (matrixHeight F n)`,
- every regular elliptic `γ` (`IsRegularElliptic`: characteristic polynomial separable and
  irreducible),

there is a family `o : G → (G ⧸ Z → ℂ)` with `o x (gZ) = f(g x g⁻¹)` for all `x, g ∈ G`, an
open set `U ∋ γ` and a real `B` such that

1. for every `x ∈ U` the function `o x` is `μ`-integrable and `∫_{G/Z} |o x| dμ ≤ B`;
2. the orbital integral `x ↦ ∫_{G/Z} o x dμ` is continuous at `γ` (as a function on `G`).

The value `f(g x g⁻¹)` depends only on `gZ`, since central elements commute with `x`; the family
`o` records this descent. The statement has the shape of
`EllipticOrbitalCoefficientContinuityStatement` (module
`Langlands.BaseChange.EllipticOrbitalCoefficientContinuityStatement`), with the coefficient of a
square-integrable representation replaced by an arbitrary Schwartz function.

## The Schwartz space

`HarishChandraSchwartz.schwartzSubmodule Ξ σ` is the union, over the compact open subgroups `H`
of `G`, of the level spaces `levelSubmodule Ξ σ H`: the functions bi-invariant under `H` whose
seminorms `ν_r(f) = sup_g |f(g)| Ξ(g)⁻¹ (1 + σ(g))^r` are finite for every real `r`. Here
`σ = matrixHeight F n` is Waldspurger's height `log max(‖y‖, ‖y⁻¹‖)` for the standard embedding,
with `‖·‖` the largest absolute value of an entry, and `Ξ = minorSphericalWeight F n` is the
product `∏_{0 < d < n} |det y|^{d/n} / minorNorm d y` of the module
`Langlands.BaseChange.GeneralLinearSchwartzWeights`, whose Markdown explains why this weight
defines the same seminorm conditions as Harish-Chandra's spherical function (Waldspurger, I.1 (4)
and Lemma II.1.1). This is the space

`C(G) = ⋃_K C_K(G)`,
`C_K(G) = {f ∈ C(K\G/K) : sup_z |f(z)| Ξ(z)⁻¹ (1 + ‖z‖)^N < ∞ for all N > 0}`

of Clozel's §2 (printed p. 102), `K` running over the compact open subgroups.

## Source and mathematical content

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic group*,
in Barker and Sally (eds.), *Harmonic Analysis on Reductive Groups*, Progr. Math. 101,
Birkhäuser (1991), §2, printed pp. 102–105 (PDF pp. 113–116). Literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`, SHA-256
`c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`. Clozel works with a
connected reductive group over a `p`-adic field of characteristic zero; here the group is
`GL_n`.

- (2.1), printed p. 103: the orbital integral `O_γ(f) = ∫_{G_γ(F)\G(F)} f(g⁻¹ γ g) dg/dg_γ`.
- Theorem 2, printed p. 103: `O_γ` extends continuously to `C(G)`; for `f ∈ C(G)` the integral
  defining `O_γ(f)` is absolutely convergent.
- Proposition 1 and Proposition 2, printed p. 105: for a compact open `K` and a semisimple `σ`
  there is a neighbourhood `V_T` of `σ` in each Cartan subgroup `T` through `σ`, determined by
  `K`, on which the Shalika germ expansion `O_t(f) = ∑_u Γ_u^T(t) O_{σu}(f)` holds for all
  `f ∈ C_K(G)` (Proposition 2 extends Proposition 1 from compactly supported `K`-bi-invariant
  functions to `C_K(G)`), with `O_t` defined through fixed measures on `T\G`.

Correspondence with the proposition:

- For regular elliptic `γ` the centralizer `G_γ = T` is an elliptic torus and `T/Z` is compact,
  so the integral of `gZ ↦ f(g γ g⁻¹)` over `G/Z` is a positive multiple of Clozel's `O_γ(f)`
  (after `g ↦ g⁻¹`, which exchanges the two coset spaces). Theorem 2 gives the integrability in
  item 1 at each regular elliptic point.
- At `σ = γ` regular elliptic, `G_σ = T` and the only unipotent class in `T` is `{1}`, so the germ
  expansion of Proposition 2 reads `O_t(f) = Γ(t) O_γ(f)` for `t ∈ V_T ∩ T_reg`, with `Γ` locally
  constant and `Γ(γ) = 1`. Every element of `G` close to `γ` is conjugate to an element of `T`
  close to `γ` (the map `(g, t) ↦ g t g⁻¹` is submersive at regular `t`), and the integral over
  `G/Z` is conjugation invariant. Applied to `f` and to `|f|` (which lies in `C_K(G)` with `f`),
  this gives the uniform bound in item 1 and the continuity in item 2.

The proposition is a derived form of Theorem 2 and Proposition 2 for `GL_n`, recording only
local boundedness and continuity at `γ`, which are weaker than the local constancy given by the
germ expansion. The neighbourhood `U` may depend on `f`.
