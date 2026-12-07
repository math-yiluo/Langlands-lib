# Meromorphic families from holomorphic continuation on a cone

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation`.

Fix `F` with `RCLike F` (`ℝ` or `ℂ`), block shapes `B`, `B'` of `N` and blocks `π`, `π'`. Write
`K = unitaryCompact F N` and `I(π, s)_K = inducedKFinite π s`. As in the module
`Archimedean.PrincipalSeriesKPicture`, families of characters `χ`, `χ'` describe `π`, `π'` as
families of character blocks (hypotheses `hχ`, `hχmem`, `hχ'`, `hχ'mem`), `h`, `h'` are flat
weights, and `FlatWeight.shift χ hχ hχmem s t : I(π, s)_K → I(π, t)_K` is multiplication by the
flat section `h_{t - s}`.

The module proves the familiar principle behind the meromorphic continuation of intertwining
integrals in the compact picture of principal series. Let the target parameter map `θ'` be
coordinatewise holomorphic, let `C` be a nonempty open set of parameters, and let the prescribed
denominator `den` be entire with `den(s) ≠ 0` for every `s ∈ C`. Suppose that for a family of
`(𝔤, K)`-maps `A(s)`, typically given by convergent integrals on `C`, every compact-picture
coefficient `s ↦ den(s) (A(s)(h_s f₀))(k)` of flat sections agrees on `C` with an entire function.
Then `A` has a meromorphic presentation along `id` and `θ'` with denominator `den` whose value at
every `s ∈ C` is `A(s)`. Only the values of `A` on `C` are used. The continuation is built from
the coefficients and is an element of `MeromorphicFamily π π' id θ'` (module
`NormalizedIntertwining.Archimedean.Basic`). The nonvanishing of `den` on `C` is needed: a
`MeromorphicFamily` requires a denominator that is not identically zero.

## Definitions

- `compactToUnitary k`: an element `k` of `K` as an element of `Matrix.unitaryGroup (Fin N) F`.
- `compactRight k : (K → ℂ) →ₗ[ℂ] (K → ℂ)`, for a unitary matrix `k`: right translation,
  `(compactRight k φ)(k₂) = φ(k₂ k)`.

## Main results

Linear algebra and continuation, for a normed complex space `T` of parameters:

- `differentiable_dual_apply`: if `E` is finite-dimensional and `λ : T → E^*` is entire at every
  vector (`t ↦ λ(t)(e)` is entire for each `e`), then `t ↦ g(λ(t))` is entire for every
  `g ∈ E^{**}`.
- `dual_family_mem`: such a family that lies in a subspace `W ⊆ E^*` for all `t` in a nonempty
  open set lies in `W` for all `t`.
- `differentiable_dual_restrict`: if such a family lies in `W` everywhere, then
  `t ↦ Λ(λ(t))` is entire for every linear functional `Λ` on `W`.
- `exists_entire_extension`: let `a : T → (V →ₗ[ℂ] (K → ℂ))` be a family of linear maps from a
  complex vector space `V` to functions on a set `K`. If each coefficient `s ↦ a(s)(v)(k)` agrees
  on a nonempty open set `C` with an entire function, then there is a family `Φ` of linear maps,
  entire at every vector and every point of `K`, with `Φ(s) = a(s)` for `s ∈ C`.
- `exists_landing`: let `Φ : T → (V →ₗ[ℂ] (K → ℂ))` be entire at every vector and every point,
  and let `ρ k` be maps of `V` with `Φ(t)(v)(k) = Φ(t)(ρ k v)(1)`, such that the vectors `ρ k v`
  (`k ∈ K`) lie in a finite-dimensional subspace for each `v`. If `Φ(s)(v)` lies in a subspace
  `R` of functions on `K` for every `s` in a nonempty open set and every `v`, then
  `Φ(t)(v) ∈ R` for all `t` and `v`, and `t ↦ Λ(Φ(t)(v))` is entire for every linear functional
  `Λ` on `R`.

Inductions of character blocks:

- `toUnits_compactToUnitary`: `compactToUnitary k` and `k` have the same underlying invertible
  matrix.
- `compactRight_apply_one`: `(compactRight (compactToUnitary k) φ)(1) = φ(k)`.
- `kRestriction_inducedRep`: restriction to `K` turns the right translation by a unitary
  matrix `k` on `I(π, s)_K` into `compactRight k`.
- `mem_coefficientIntertwiners_of_real`: a linear map `T : I(π, s)_K → I(π', s')_K` that
  commutes with the action of `K` and with the right derivatives `R(X)` for all matrices `X`
  with entries in `F` is a map of `(𝔤, K)`-modules (an element of
  `HarishChandraPair.coefficientIntertwiners`). The complexified Lie algebra action is
  determined by the real directions `1 ⊗ X`.

Main theorem:

- `exists_meromorphicFamily_of_continuation χ χ' h h' hχ hχmem hχ' hχ'mem hθ' hC hne A hden
  hden_ne hG`: let `θ'` be holomorphic, `C` a nonempty open set of parameters, and
  `A(s) : I(π, s)_K → I(π', θ'(s))_K` maps of `(𝔤, K)`-modules for every `s` (`InducedMap`). Let
  `den` be entire and nonzero on `C`. Suppose that for every `f₀ ∈ I(π, 0)_K` and `k ∈ K` the
  coefficient `s ↦ den(s) (A(s)(h_s f₀))(k)` agrees on `C` with an entire function. Then there
  is `P : MeromorphicFamily π π' id θ'` with `P.den = den` and `P.value s = A(s)` for all
  `s ∈ C`. Outside `C` the values of `A` are not used.

## Proof of the main theorem

1. *Continued coefficients.* Apply `exists_entire_extension` to
   `a(s) = den(s) · (restriction to K) ∘ A(s) ∘ shift 0 s` on `V = I(π, 0)_K`. This gives a
   family `Φ(t) : I(π, 0)_K → (K → ℂ)` that is entire at every vector and point and equals
   `a(s)` on `C`.
2. *`K`-equivariance.* `Φ(t)(k·v) = compactRight k (Φ(t)(v))` holds on `C` because the shifts
   and `A(s)` commute with `K`. By the identity theorem
   (`Langlands.Analysis.eq_of_differentiable_eqOn_open`) it holds for all `t`.
3. *Landing.* A `K`-finite vector has its `K`-translates in a finite-dimensional subspace. For
   `s ∈ C`, `Φ(s)(v)` is the restriction to `K` of `shift (θ'(s)) 0 (den(s) A(s)(shift 0 s v))`,
   so it lies in the range `R` of the restriction map on `I(π', 0)_K`. `exists_landing` gives
   `Φ(t)(v) ∈ R` for all `t`. Restriction to `K` is injective on `I(π', 0)_K`
   (`kRestriction_injective`). Composing with the inverse of
   `LinearEquiv.ofInjective` gives linear maps `Num(t) : I(π, 0)_K → I(π', 0)_K`, with
   `t ↦ Λ(Num(t)(v))` entire for every linear functional `Λ`. These maps commute with `K` and
   equal `shift (θ'(s)) 0 ∘ den(s) A(s) ∘ shift 0 s` on `C`.
4. *Numerators.* Put `num(t) = shift 0 (θ'(t)) ∘ Num(t) ∘ shift t 0`, so `num(s) = den(s) A(s)`
   on `C`, and `num(t)` commutes with `K`. Compatibility with the right derivative `R(X)` is
   checked after restriction to `K` on a flat section `h_t f₀`. By the affine formula
   `FlatWeight.shift_inducedLie_shift`, the left side becomes
   `Φ(t)(R_0(X) f₀) + ∑_l t_l Φ(t)(Q_l(X) f₀)` with the correction operators `Q_l(X)`. By
   `FlatWeight.kRestriction_inducedLie_shift`, the right side becomes the restriction of
   `R_0(X)(Num(t) f₀)` plus `(∑_l θ'(t)_l R(X) L'_l)` times `Φ(t)(f₀)`. Both sides are
   entire in `t` and agree on `C`, where `A(s)` is a map of `(𝔤, K)`-modules. So they agree for
   all `t`, and `mem_coefficientIntertwiners_of_real` makes `num(t)` a map of
   `(𝔤, K)`-modules.
5. *Compact charts.* `compactRestriction` is injective on `I(π, 0)_K`. Choose a complement `Q`
   of its range in `CompactChart F B` and let `pr` be the projection
   `LinearMap.linearProjOfIsCompl` onto `I(π, 0)_K`. Define
   `chartNumerator(t) = compactRestriction ∘ Num(t) ∘ pr`. Its coefficients are entire by step 3.
   Since the shifts do not change compact restrictions (`FlatWeight.compactRestriction_shift`),
   `compactRestriction (num(t) f) = chartNumerator(t)(compactRestriction f)`. This is the chart
   compatibility.
6. The value of `P` at `s ∈ C` is `den(s)⁻¹ num(s) = A(s)`.
