# Dual Tits representatives and their multiplication defect

Module `Langlands.Endoscopy.TransferFactor.DualTitsCocycle`, namespace
`Langlands.Endoscopy.TransferFactor.DualTits`.

## Setting

`grp ⊆ GL_n(ℂ) × W` is a matrix model of an L-group, `P : RootPairing ι ℤ X Y` a finite reduced
root pairing over `ℤ` with base `b`, `j : Hom(Y, ℂ^×) →* GL_n(ℂ)` the identification of the
dual torus `T̂ = Hom(Y, ℂ^×)` with a torus of the identity part, and `x a` the root
homomorphisms of the simple roots of `T̂`, which are the coroots `P.coroot a`
(`IsDualRootHom`, `IsDualSplitting` in `Langlands.Endoscopy.TransferFactor.ChiEmbedding`).

The structure `SimpleLifts grp b j x` assumes that every simple root `a` has a unique simple
Tits element (`IsDualSimpleTitsElement`: `m = x_a(1) u(-1) x_a(1)` for a root homomorphism `u`
of `-a^∨` with `Int(m) = s_a` on `T̂`), and that every family of simple Tits elements
satisfies the braid relations: the two alternating words of length
`orderOf (s_a s_c)` have the same product. These are exactly the two clauses of
`Langlands.Endoscopy.Cover.HasSimpleTitsLifts`.

## Actions on the dual torus

- `weylDual P ω t = t ∘ ω^∨` is the left action of the Weyl group on `T̂` through the
  coweight map (`weylDual_one`, `weylDual_mul`, `weylDual_ofIdx`); it has the same body as
  `Langlands.Endoscopy.Cover.weylOnDual`. `autDual P g` is the same action for any
  automorphism `g : RootPairing.Aut P` (`autDual_mul`, `weylDual_eq_autDual`,
  `weylDual_weylConj`: `(g ω g⁻¹) (g t) = g (ω t)`).
- `weylDual_tensorPoint`, `weylDual_tensorPoint_root`: on the points
  `tensorPoint P.toLinearMap z α : y ↦ z^{⟨α, y⟩}`, the action is the action on `α ∈ X`; for a
  root, `ω (z ⊗ α_i) = z ⊗ α_{ω i}`.
- `eq_of_forall_dual`: the points of `T̂` separate `Y` (using the perfect pairing and the points
  `2 ⊗ α`). Hence `eq_one_of_autDual` and `autDual_injective`: an automorphism of `P` is
  determined by its action on `T̂`.

## Tits representatives

- `isDualTitsElement_iff`: `IsDualTitsElement grp P b j x ω m` holds exactly when `m` is the
  product of the simple Tits elements `simpleTits h a` along a word with product `ω` and length
  `len b ω`.
- `existsUnique_isDualTitsElement` (LS §2.1): every Weyl element `ω` has a unique dual Tits
  representative; `tits h ω` denotes it (`tits_spec`, `eq_tits`, `tits_eq`, `tits_one`).
- `tits_mul_simple`, `tits_eq_mul_simple`: `n(ω s_a) = n(ω) n(s_a)` when `ω a > 0`, and
  `n(ω) = n(ω s_a) n(s_a)` when `ω a < 0`.
- `tits_conj`, `tits_mul_j`: `n(ω) j(t) n(ω)⁻¹ = j(ω t)`.
- `tits_mem` (assuming the simple `x a` are root homomorphisms in `grp`): `(n(ω), 1) ∈ grp`.
- `simpleTits_sq`: `n(s_a)² = j((-1) ⊗ α_a)`, where `α_a = P.root a` is the coroot of the dual
  simple root `a^∨`.

## The multiplication defect

`signSet b v w` is the set of roots `β > 0` with `v⁻¹ β < 0` and `(v w)⁻¹ β > 0`, and
`titsSign b v w = ∏_{β ∈ signSet b v w} (-1) ⊗ α_β ∈ T̂`.

`tits_mul_tits` (LS Lemma 2.1.A): `n(v) n(w) = j(titsSign b v w) n(v w)`.

## Conjugation by automorphisms

`tits_conj_aut`: let `c` with `(c, w) ∈ grp` act on `T̂` through an automorphism `g` of `P`
(`c j(t) c⁻¹ = j(g t)`) that permutes the simple roots and the simple root homomorphisms
(`c x_a(z) c⁻¹ = x_{g a}(z)`). Then `c n(ω) c⁻¹ = n(g ω g⁻¹)`. The rank-one case is
`simpleTits_conj_aut`, and `eq_indexEquiv_of_conj` shows that the simple root `a'` with
`c x_a c⁻¹ = x_{a'}` is necessarily `g a`.

## Provenance

The construction of the representatives and the product formula are Langlands–Shelstad,
*On the definition of transfer factors*, Math. Ann. 278 (1987), §2.1 and Lemma 2.1.A, in the
dual group: the roots of `T̂` are the coroots of `P`, so the coroot of the dual root `β^∨` is
`α_β = P.root β`, and `β^∨(-1)` in LS is the point `(-1) ⊗ α_β`. The uniqueness over reduced
words is Matsumoto's theorem (`Langlands.Group.RootBase.prod_map_eq_of_braid`); the
representatives are those of Tits, *Normalisateurs de tores I*, J. Algebra 4 (1966).

## Proof as implemented

1. **Uniqueness of representatives.** By the uniqueness clause of `SimpleLifts`, any family
   satisfying `IsDualSimpleTitsElement` is `simpleTits h` (`forall₂_iff_eq_map`); a word of
   minimal length has length `len b ω` (`Langlands.Group.RootBase.minimal_iff`). Two such
   words give the same product by `prod_map_eq_of_braid` and the braid clause.
2. **Action and membership.** `tits_conj` multiplies the rank-one relations
   `n(s_a) j(t) n(s_a)⁻¹ = j(s_a t)` along a reduced word; `tits_mem` multiplies the
   memberships of `x_a(1)` and `u(-1)`.
3. **Square.** Put `t₀ = i ⊗ α_a`. Then `t₀(a^∨) = i² = -1`, so `Int(j(t₀))` inverts `x_a(1)`
   and `u(-1)` and hence `m = n(s_a)`. On the other hand `Int(j(t₀)) m = j(t₀ · (s_a t₀)⁻¹) m`
   by the rank-one action, so `m² = j(t₀ · (s_a t₀)⁻¹)⁻¹`, which evaluates to
   `y ↦ (-1)^{⟨α_a, y⟩}` since `⟨α_a, s_a y⟩ = -⟨α_a, y⟩`.
4. **Product formula.** Induction on `len b w`. Write `w = y s_a` with `len b y = len b w - 1`,
   so `y a > 0` and `n(w) = n(y) n(s_a)`. If `(v y) a > 0`, then `n(vy) n(s_a) = n(vyw)` and
   `signSet b v (y s_a) = signSet b v y` (`signSet_mul_simple_of_isPos`). Otherwise
   `n(vy) = n(v y s_a) n(s_a)`, the square law contributes `(-1) ⊗ α_a`, moving it past
   `n(v y s_a)` turns it into `(-1) ⊗ α_{v y s_a (a)}`, and `signSet b v (y s_a)` is
   `signSet b v y` with this root added (`signSet_mul_simple_of_not_isPos`). The set
   computations use that `s_a` permutes the positive roots other than `a`.
5. **Conjugation.** `eq_indexEquiv_of_conj` compares the weights by which `j(T̂)` acts on
   `c x_a c⁻¹ = x_{a'}`: they are `a'^∨` and `g a^∨`, and coroots are injective. For
   `simpleTits_conj_aut`, conjugating the data `(u, x_a(1) u(-1) x_a(1), s_a)` of `n(s_a)` by
   `c` gives data for the simple root `g a`, whose reflection is `g s_a g⁻¹`
   (`Langlands.Group.RootBase.conj_reflection`); uniqueness identifies it with `n(s_{g a})`.
   `tits_conj_aut` maps a reduced word of `ω` letterwise by `g`, which is a reduced word of
   `g ω g⁻¹` (`Langlands.Group.RootBase.len_weylConj`).
