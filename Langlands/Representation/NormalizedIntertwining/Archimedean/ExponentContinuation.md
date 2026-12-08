# Continuation of families of maps between block inductions

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.ExponentContinuation`.

Fix `F` with `RCLike F` (`ℝ` or `ℂ`), a block shape `B` of `N` and blocks `π`. Write
`K = unitaryCompact F N`, `I(π, s)_K = inducedKFinite π s` for the `K`-finite vectors of the
normalized parabolic induction of Mœglin–Waldspurger (§I.1), `R(X)` for the right derivative
in the direction of a real matrix `X` (`rightDerivative`; on `I(π, s)_K` it is
`inducedLie π s (1 ⊗ₜ X)`), and `w_d = exponentWeight B d` for the smooth weight of the
module `Archimedean.CompactWeights`, which transforms on the left under the parabolic subgroup
by `∏_l |det m_l|^{d_l}` and is identically one on `K`. Multiplication by `w_{t - s}` is the
map `changeExponents B π s t : I(π, s)_K → I(π, t)_K`; it does not change compact pictures
(`compactRestriction_changeExponents`).

The module proves a continuation principle for families of `(𝔤, K)`-maps between inductions of
arbitrary blocks (`MeromorphicFamily.exists_of_continuation`), the counterpart for general
exponent maps of `exists_meromorphicFamily_of_continuation` in the module
`Archimedean.PrincipalSeriesContinuation`, which treats principal series and flat sections. To
compare right derivatives at different exponents it uses the definition `exponentCorrection`
and the formula `inducedLie_changeExponents` of the module `Archimedean.ExponentWeightCalculus`:
the right derivative after a change of exponents is
`R(X)(w_{t-s} f) = w_{t-s} (R(X) f + ∑_l (t_l - s_l) R(X)(blockLog B l) f)`.

## Main result

Continuation:

- `MeromorphicFamily.exists_of_continuation`: let `B'` be a second block shape of `N` with
  blocks `π'`, let `θ : ℂ^ι → ℂ^{B.length}` and `θ' : ℂ^ι → ℂ^{B'.length}` be coordinatewise
  holomorphic, let `C ⊆ ℂ^ι` be nonempty and open, and let `A(t) : I(π, θ(t))_K → I(π', θ'(t))_K`
  be maps of `(𝔤, K)`-modules (`InducedMap`), of which only the values on `C` matter. Let `den` be
  entire with `den(s) ≠ 0` for `s ∈ C`. Suppose:
  - (`hL`) for every `f ∈ I(π, 0)_K` the compact pictures of `A(s)(changeExponents 0 (θ(s)) f)`,
    `s ∈ C`, lie in one finite-dimensional subspace of `CompactChart F B'`;
  - (`hG`) for every `f ∈ I(π, 0)_K`, `k ∈ K` and `m` in the Levi subgroup of `B'`, the
    function `s ↦ den(s) · (compact picture of A(s)(changeExponents 0 (θ(s)) f))(k)(m)` agrees
    on `C` with an entire function.

  Then there is `P : MeromorphicFamily π π' θ θ'` with `P.den = den` and `P.value s = A(s)`
  for every `s ∈ C`.

## Proof of the main theorem

Write `E_{s→t}` for `changeExponents s t` on either side and `c'` for the injective map sending
`f ∈ I(π', 0)_K` to its compact picture, read as a function on `K × M'` (`M'` the Levi
subgroup of `B'`). Since `E` does not change compact pictures, `c'(E_{r→0} w)` is the compact
picture of `w`.

1. *Continued coefficients.* Apply `exists_entire_extension` (module
   `Archimedean.PrincipalSeriesContinuation`) to `a(s) = den(s) · c' ∘ A(s) ∘ E_{0→θ(s)}` on
   `I(π, 0)_K`, using `hG`. This gives a family `Φ(t) : I(π, 0)_K → (K × M' → ℂ)`, entire in `t`
   at every vector and point, with `Φ(s) = a(s) = c' ∘ E_{θ'(s)→0} ∘ den(s) A(s) ∘ E_{0→θ(s)}`
   for `s ∈ C`.
2. *Landing.* Fix `v`. For `s ∈ C`, `Φ(s)(v)` lies in the finite-dimensional space
   `W = range c' ⊓ (image of the space of hL)`. Interpolation in `W`
   (`Langlands.Archimedean.RealLeviProducts.exists_interp`) gives finitely many points `p_j`
   and vectors `b_j ∈ I(π', 0)_K` with `w = ∑_j w(p_j) c'(b_j)` for every `w ∈ W`. Both sides of
   `Φ(t)(v) = ∑_j Φ(t)(v)(p_j) c'(b_j)` are entire in `t` at every point and agree on `C`, so by
   the identity theorem (`Langlands.Analysis.eq_of_differentiable_eqOn_open`) they agree for all
   `t`. Hence `Φ(t)(v)` lies in the range of `c'`, and the inverse of `LinearEquiv.ofInjective`
   gives linear maps `Num(t) : I(π, 0)_K → I(π', 0)_K` with `c' ∘ Num(t) = Φ(t)`,
   `Num(t)(v) = ∑_j Φ(t)(v)(p_j) b_j`, and `t ↦ Λ(Num(t)(v))` entire for every linear functional
   `Λ`. On `C`, `Num(s) = E_{θ'(s)→0} ∘ den(s) A(s) ∘ E_{0→θ(s)}`.
3. *`K`-equivariance of `Num(t)`.* By `compactRestriction_inducedRep'`, the compact picture of
   `Num(t)(v)` translated by `q` is `Φ(t)(v)` at shifted points. On `C` this matches
   `Φ(t)(q · v)` because `E` and `A(s)` commute with `K`; the identity theorem extends this to
   all `t`.
4. *Numerators.* Put `num(t) = E_{0→θ'(t)} ∘ Num(t) ∘ E_{θ(t)→0}`. Then `num(s) = den(s) A(s)`
   on `C` and `num(t)` commutes with `K`. For compatibility with `R(X)`, write a vector of
   `I(π, θ(t))_K` as `E_{0→θ(t)} f₀`. For every parameter `r` and point `q`, by
   `inducedLie_changeExponents`:
   - the compact picture of `num(r)(R(X)(E_{0→θ(r)} f₀))` at `q` is
     `Φ(r)(R(X) f₀)(q) + ∑_l θ(r)_l Φ(r)(exponentCorrection π 0 l X f₀)(q)`;
   - the compact picture of `R(X)(num(r)(E_{0→θ(r)} f₀))` at `q` is
     `c'(R(X)(Num(r) f₀))(q) + ∑_l θ'(r)_l c'(exponentCorrection π' 0 l X (Num(r) f₀))(q)`.

   Both are entire in `r` (by step 1, step 2 and the holomorphy of `θ`, `θ'`). They agree on
   `C`, where `num(s) = den(s) A(s)` and `A(s)` commutes with `R(X)`. By the identity theorem
   they agree at `r = t`, and the injectivity of compact pictures
   (`compactRestriction_injective`) gives `num(t) ∘ R(X) = R(X) ∘ num(t)`. Then
   `mem_coefficientIntertwiners_of_real` makes `num(t)` a map of `(𝔤, K)`-modules.
5. *Compact charts.* Let `pr` be the projection `LinearMap.linearProjOfIsCompl` from
   `CompactChart F B` onto `I(π, 0)_K` along a complement of the range of the injective map
   `compactRestriction`, and put `chartNumerator(t) = compactRestriction ∘ Num(t) ∘ pr`. Its
   coefficients are entire by step 2. Since `E_{θ(t)→0} f = pr (compactRestriction f)` and
   `E_{0→θ'(t)}` does not change compact pictures,
   `compactRestriction (num(t) f) = chartNumerator(t) (compactRestriction f)`.
6. With `den` as denominator (nonzero at any point of `C`), the value at `s ∈ C` is
   `den(s)⁻¹ num(s) = A(s)`.

## Origin

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1: the normalized induced representations `I(π, s)` and the meromorphic families
  of intertwining operators between them (printed pp. 607–608), which the continuation
  principle of this module is used to present.
- The continuation principle is internal to the Library. It is the standard argument for
  meromorphic continuation in the compact picture: a family of operators given on an open set
  of parameters, whose compact-picture coefficients continue holomorphically, is continued by
  the identity theorem, and the relations it satisfies on the open set (commuting with `K` and
  with the right derivatives) persist.
