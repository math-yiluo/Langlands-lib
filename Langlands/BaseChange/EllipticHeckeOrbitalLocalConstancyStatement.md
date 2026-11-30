# Local constancy of elliptic orbital integrals of bi-invariant test functions on GL_n

Lean module: `Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyStatement`. The file states
the proposition `EllipticHeckeOrbitalLocalConstancyStatement.{u}` and does not prove it.

## The statement

Let `F : Type u` be a nonarchimedean local field of characteristic zero, `0 < n`,
`G = GL_n(F)` (`GeneralLinear n F`) with center `Z`, and give `G ⧸ Z` its Borel σ-algebra
(`centralQuotientMeasurableSpace`). For every Haar measure `μ` on `G ⧸ Z`, every regular elliptic
`γ` (`IsRegularElliptic`) and every compact open subgroup `K` of `G` (an open subgroup whose
underlying set is compact) there is an open set `U ∋ γ` with the following property. For every
`f : G → ℂ` that is bi-invariant under `K` (`HarishChandraSchwartz.IsBiInvariant`) and has compact
support, and every `x ∈ U`,

`∫_{G/Z} f(g x g⁻¹) dμ(gZ) = ∫_{G/Z} f(g γ g⁻¹) dμ(gZ)`.

The integrands are written at the representative `Quotient.out q` of `q = gZ`. They do not depend
on the representative, because central elements commute with `x`. The integrals are Bochner
integrals. The neighbourhood `U` depends on `γ` and `K` (and on nothing else), but not on `f`.

## Source

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic group*,
in Barker and Sally (eds.), *Harmonic Analysis on Reductive Groups*, Progr. Math. 101,
Birkhäuser (1991), §2, Literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b` (PDF page = printed
page + 11).

- (2.3), printed p. 104: for a semisimple `σ`, a Cartan subgroup `T ∋ σ` and
  `f ∈ C_c^∞(G)`, the Shalika germ expansion `O_t(f) = Σ_u Γ_u^T(t) O_{σu}(f)` holds for
  `t ∈ T_reg` close enough to `σ`, with `O_t(f) = ∫_{T\G} f(g⁻¹ t g) dg/dt` for fixed measures.
- Proposition 1, printed p. 105: for a fixed compact open `K` there is a neighbourhood `V_T` of
  `σ` in `T` such that the expansion holds on `V_T ∩ T_reg` for every `f ∈ 𝓗_K`, the compactly
  supported `K`-bi-invariant functions. The proof uses Howe's finiteness theorem on the group
  (Theorem 1, printed p. 103).

A. J. Silberger, *Introduction to harmonic analysis on reductive p-adic groups*, Princeton
University Press (1979), Literature ID `silberger-1979-harmonic-analysis` (PDF page = printed
page + 6). Its §4.8 assumes characteristic zero (printed p. 211).

- Printed p. 198: for a Cartan subgroup `Γ`, a regular element `γ ∈ Γ'` and `f ∈ C_c^∞(G)`,
  `F_f^{G/Γ}(γ) = |D(γ)|^{1/2} ∫_{G/Γ} f(x γ x⁻¹) dx*`.
- Corollary 4.8.3, printed p. 213: for a Cartan subgroup `Γ`, an open compact subgroup `K₀` and
  `γ₀ ∈ Γ'`, there is a neighbourhood `ω` of `γ₀` in `Γ'` such that
  `F_f^{G/Γ}(γ) = F_f^{G/Γ}(γ₀)` for all `f ∈ C_c(G/K₀)` and `γ ∈ ω`. The functions in `C_c(G/K₀)`
  need only be right `K₀`-invariant. The proof (printed pp. 213–215) rests on Howe's
  Theorem 4.8.1. The section proves that theorem "modulo Howe's unpublished result
  Theorem 4.8.6" (printed p. 211).

Laurent Clozel, *Orbital integrals on p-adic groups: a proof of the Howe conjecture*, Ann. of
Math. (2) 129 (1989), 237–251, Literature ID `clozel-1989-howe-conjecture` (PDF page = printed
page − 235). Here `G` is the group of rational points of a connected reductive group over a
`p`-adic field of characteristic zero, and `𝓗_K` is the algebra of compactly supported
`K`-bi-invariant functions.

- Theorem 1, printed pp. 237 and 249: for `K` compact open and `Ω` invariant and compact modulo
  conjugation, the restrictions to `𝓗_K` of the invariant distributions supported in `Ω` span a
  finite-dimensional space.
- Proposition 2, printed p. 250: for a Cartan subgroup `T` and a compact subset `Ω` of `T`, the
  orbital integrals at the regular points of `Ω`, as linear forms on `𝓗_K`, span a
  finite-dimensional space. The proof (printed pp. 250–251) is unconditional. It uses Kazhdan's
  density theorem.

## Relation to Proposition 1

The proposition is the case of Proposition 1 at a regular elliptic `σ = γ`, for `GL_n`. Then
the centralizer `T` of `γ` is an elliptic torus and the only unipotent class in `T` is `{1}`. The
expansion reads `O_t(f) = Γ(t) O_γ(f)` with a single germ `Γ`. For one fixed `f ∈ C_c^∞(G)`, the
orbital integrals `O_t(f)` at the regular points `t` of `T` are locally constant in `t`.
Choosing `f` with `O_γ(f) ≠ 0` shows `Γ = 1` near `γ`. Hence `O_t(f) = O_γ(f)` for `t` in a
neighbourhood of `γ` in `V_T ∩ T_reg` and all `f ∈ 𝓗_K`.

Silberger's Corollary 4.8.3 gives the same conclusion directly, for `Γ = T` and `K₀ = K`. The
factor `|D(γ)|^{1/2}` does not matter: `D(t)` lies in `F` and depends continuously on `t`, and
it does not vanish at `γ`. So `|D(t)|`, a power of `q`, is constant near `γ`.

Clozel's Proposition 2 of 1989 also gives the conclusion on the torus directly, without the germ
expansion. Take a compact open neighbourhood `ω` of `γ` in `T_reg`, and let `V` be the
finite-dimensional span of the orbital integrals `Λ_t` (`t ∈ ω`) on `𝓗_K`. Since `V` is
finite-dimensional, there are `f_1, …, f_m ∈ 𝓗_K` such that the only element of `V` vanishing at
every `f_i` is zero. So an element of `V` is determined by its values at the `f_i`. For each
fixed `f_i`, `t ↦ Λ_t(f_i)` is locally constant
on `T_reg`, so all `m` of these functions are constant on some neighbourhood of `γ` in `ω`. On
that neighbourhood `Λ_t = Λ_γ` on all of `𝓗_K`.

- Since `T / Z` is compact, the integral over `G / Z` of `g ↦ f(g t g⁻¹)` is a fixed positive
  multiple of `O_t(f)`, after the inversion `g ↦ g⁻¹` that exchanges `T \ G` and `G / T`.
- The conjugation map `(k, t) ↦ k t k⁻¹` is submersive at `(1, γ)`, so the conjugates of the
  points of `V_T` by a small compact open subgroup cover an open neighbourhood `U` of `γ`. Moving
  `x = k t k⁻¹` to `t` is the right translation `gZ ↦ gkZ` of `G / Z`, which preserves `μ`.
