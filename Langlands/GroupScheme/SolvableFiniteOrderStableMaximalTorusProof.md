# A finite-order automorphism of a connected solvable group stabilizes a maximal torus

`Langlands.GroupScheme.solvableFiniteOrderStableMaximalTorus.{u}` proves
[`Langlands.GroupScheme.SolvableFiniteOrderStableMaximalTorusStatement.{u}`](SolvableFiniteOrderStableMaximalTorusStatement.md).
Let `H` be a smooth, affine, connected and solvable group scheme over an algebraically
closed field `K` of characteristic zero, and `α` an automorphism of `H` with `α ^ m = 1`,
`m > 0`. Then `H` has a maximal torus `j : T ⟶ H` and an endomorphism `β` of `T` with
`β ≫ j = j ≫ α`.

This is the case of finite-order automorphisms in characteristic zero of R. Steinberg,
*Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968), 7.6.
Steinberg writes `G = TU`, realizes `σ` as conjugation by a semisimple element `s` of a
larger group, and shows by induction on the derived length of `U` that a semisimple
element `us` (`u ∈ U`) is conjugate to `s`. The Lean proof follows the same first steps
(the decomposition `H = U ⋊ T₀` and conjugacy of maximal tori) but replaces the induction
by the vanishing of the first cohomology of a finite diagonalizable group with
coefficients in a smooth unipotent group, which the Library proves in
`diagonalizableUnipotentCocycle.exists_coboundary_of_smooth`.

Throughout, `pt` is the identity test scheme `Spec K ⟶ Spec K`, so that `pt ⟶ G.X` is the
group `G(K)` of `K`-points, and `Int(g)` is the inner automorphism `H.innerIso g`.

## Twisted norms

For a group `G` with a family of endomorphisms `P n` (in the application, `P n` is the
action of `α ^ n` on points), `twistedNorm P x n` is defined by `N₀ = 1` and
`N_{n+1} = x · P₁(N_n)`; when `P n = α ^ n` this is `x · α(x) ⋯ α^{n-1}(x)`. Assuming `P`
is an action of `ℕ` (`P 0 = id`, `P (a + b) = P a ∘ P b`):

- `twistedNorm_add`: `N_{a+b}(x) = N_a(x) · P_a(N_b(x))`; `twistedNorm_succ'`:
  `N_{n+1}(x) = N_n(x) · P_n(x)`.
- `twistedNorm_add_period`, `twistedNorm_mod`: if `N_m(x) = 1` then `N_n(x)` depends only
  on `n` modulo `m`.
- `mul_twistedNorm_period`: if `P m = id` then `x · P₁(N_m(x)) = N_m(x) · x`.
- `twistedNorm_inv_mul`: if `a · P₁(r) · a⁻¹ = r` then `N_n(r⁻¹ a) = r⁻ⁿ · N_n(a)`.
- `twistedNorm_inv_mul_eq_one`: if moreover `P m = id`, the map `y ↦ y ^ m` is injective on
  `G`, and `r ^ m = N_m(a)`, then `a · P₁(r) · a⁻¹ = r` and `N_m(r⁻¹ a) = 1`. Indeed
  `a · P₁(N_m(a)) · a⁻¹ = N_m(a)` by `mul_twistedNorm_period`, so `a · P₁(r) · a⁻¹` is an
  `m`-th root of `N_m(a)` and equals `r`.
- `map_twistedNorm`: a homomorphism `f` with `f ∘ P₁ = Q₁ ∘ f` carries `N_n(x)` for `P` to
  `N_n(f x)` for `Q`.

## The cocycle of an element of trivial twisted norm

For an automorphism `α` of a group scheme `U` over `K`, `powPoints α n` is the action of
`α ^ n` on `U(K)` (through `FiniteOrderAction.powHom`); `powPoints_zero`, `powPoints_add`
and `powPoints_period` say it is an action of `ℕ` that factors through `ℤ/m` when
`α ^ m = 1`.

Let `ζ` be a primitive `m`-th root of unity and `rootsAction K m hζ α hα` the action of the
diagonalizable group `D(ℤ/m)` (the group of `m`-th roots of unity, `rootsGroup K m`) on `U`
through `α`, from the module `Torus.FiniteOrderDiagonalizableAction`. A point of `D(ℤ/m)` is
locally of constant label `i` (`pointLabel`), and acts by `α ^ i`.

- `normMap hζ α e : D(ℤ/m) ⟶ U` is glued from the constant points `N_i(e)` over the locus of
  label `i` (`ConstantFinite.glue`); `comp_normMap_of_label` evaluates it on a test point of
  constant label.
- `normCocycle hζ hα he`: if `N_m(e) = 1`, the morphism `T ⊗ D(ℤ/m) ⟶ U` given by `normMap`
  is a cocycle of `rootsAction` (`AutomorphicAction.Cocycle`). On test points of constant
  labels `i` and `i'` the cocycle identity is `N_{i+i'}(e) = N_i(e) · α^i(N_{i'}(e))`, which is
  `twistedNorm_add` together with `twistedNorm_mod` for the reduction of `i + i'` modulo `m`.
- `normCocycle_eval_zeta`: the cocycle evaluated at the point `ζ` (label `1`) is `e`.
- `exists_eq_mul_powPoints_inv`: if `U` is smooth, affine and unipotent, `K` is algebraically
  closed of characteristic zero, and `N_m(e) = 1`, then `e = v · α(v⁻¹)` for some `v ∈ U(K)`.
  The Library's `diagonalizableUnipotentCocycle.exists_coboundary_of_smooth` writes
  `normCocycle` as the coboundary of some `v`; `AutomorphicAction.eval_coboundary` evaluated
  at `ζ` gives `e = v · α(v)⁻¹`.
- `pow_bijective`: for `U` affine, locally of finite type and unipotent over an algebraically
  closed field of characteristic zero, `x ↦ x ^ m` is a bijection of `U(K)`. The Library's
  `unipotentPowerBijective` gives this over `Spec (AlgebraicClosure K)`, and
  `toAlgebraicClosure K` is an isomorphism (`isIso_toAlgebraicClosure`); `pointsMulEquivOfIso`
  transports the bijection.

## Restriction, normalizers and centralizers

- `cancel_of_mono`: a homomorphism of group schemes whose underlying morphism is a
  monomorphism can be cancelled on the right.
- `exists_restrict`: let `u : U ⟶ H` be a closed subgroup such that `u ≫ f` has range in the
  range of `u` for every automorphism `f` of `H`. Then an automorphism `α` of `H` restricts to
  an automorphism `αU` of `U` with `αU ≫ u = u ≫ α`, and `α ^ m = 1` implies `αU ^ m = 1`.
  The restrictions of `α` and `α⁻¹` are `SubgroupFunctor.IsRepresentedBy.liftOfLE`, and they
  are inverse because `u` is a monomorphism.
- `exists_twistedNorm_normalizing`: if `(i ≫ α) ≫ Int(x) = φ ≫ i` for a torus `i : T ⟶ G` and
  an automorphism `φ` of `T`, then for every `n` there is an automorphism `ψ` of `T` with
  `i ≫ α ^ n ≫ Int(N_n(x)) = ψ ≫ i`. The induction step uses
  `Int(x · α(y)) = Int(α(y)) ≫ Int(x)` (`innerIso_mul_hom`) and
  `Int(y) ≫ α = α ≫ Int(α(y))` (`innerIso_hom_comp`).
- `mem_centralizerPoints_of_pow`: let `u : U ⟶ H` be a normal subgroup whose underlying
  morphism is a monomorphism, with `x ↦ x ^ m` injective on `U(K)`, and `j : T ⟶ H` with `T`
  reduced and locally of finite type over an algebraically closed `K`. If the image of `r ^ m`
  centralizes `j`, so does the image of `r`. For `y` the image of a point of `T`, normality
  gives `r' ∈ U(K)` with image `y · r · y⁻¹`; its `m`-th power has image
  `y · r ^ m · y⁻¹ = r ^ m`, so `r' = r`. Hence conjugation by `r` fixes every `K`-point of
  `T`, and `hom_ext_rationalPoints` upgrades this to `j ≫ Int(r) = j`.

## The proof

1. `TorusExistence.exists_isMaximalTorus` gives a maximal torus `j₀ : T₀ ⟶ H`, and
   `solvableMaximalTorusSemidirect` gives a smooth connected unipotent normal closed subgroup
   `u : U ⟶ H` containing every unipotent closed subgroup, with
   `U × T₀ ⟶ H, (n, t) ↦ n · t` an isomorphism.
2. For an automorphism `f` of `H`, `u ≫ f` is a closed subgroup with unipotent source, so its
   range lies in that of `u`. `exists_restrict` gives `αU` with `αU ≫ u = u ≫ α` and
   `αU ^ m = 1`; on points, `u(αU(y)) = α(u(y))`.
3. `j₀ ≫ α` is a maximal torus (`IsMaximalTorus.comp_iso`), so `maximalTorusConjugacy` gives
   `g ∈ H(K)` and `φ : T₀ ≅ T₀` with `(j₀ ≫ α) ≫ Int(g) = φ ≫ j₀`. Write
   `g⁻¹ = u(n) · j₀(t)` (`exists_factorization_of_isIso_subgroupMultiplication`); then
   `g = j₀(t⁻¹) · u(n⁻¹)`. Conjugation by `j₀(t⁻¹)` is trivial on `T₀` since `T₀` is
   commutative (`SplitExistence.innerIso_hom_eq_id_of_comm`), so
   `(j₀ ≫ α) ≫ Int(u(a)) = φ ≫ j₀` for `a = n⁻¹`.
4. By `exists_twistedNorm_normalizing` with `n = m` and `α ^ m = 1`, `u(N_m(a))` normalizes
   `j₀` (`map_twistedNorm` identifies the twisted norms in `U(K)` and `H(K)`). As `H` is
   solvable, it centralizes `j₀`
   (`IsMaximalTorus.mem_centralizerPoints_of_mem_normalizerPoints_of_isSolvable`).
5. `pow_bijective` gives `r ∈ U(K)` with `r ^ m = N_m(a)`, and `twistedNorm_inv_mul_eq_one`
   gives `N_m(e) = 1` for `e = r⁻¹ a`. By `mem_centralizerPoints_of_pow` (with `T₀` reduced,
   being smooth), `u(r)` centralizes `j₀`, hence `(j₀ ≫ α) ≫ Int(u(e)) = φ ≫ j₀`.
6. `exists_eq_mul_powPoints_inv` writes `e = v · αU(v⁻¹)`, so
   `α(u(v⁻¹)) = u(v⁻¹) · u(e)`.
7. Take `j = j₀ ≫ Int(u(v⁻¹))`, a maximal torus by `IsMaximalTorus.comp_iso`, and `β = φ`.
   Then
   `j ≫ α = j₀ ≫ α ≫ Int(α(u(v⁻¹))) = (j₀ ≫ α) ≫ Int(u(e)) ≫ Int(u(v⁻¹)) = φ ≫ j`.

Characteristic zero enters twice: in `exists_coboundary_of_smooth` (through its
`CharZero` alternative) and in `pow_bijective`, which needs `m` to be invertible in `K`.
