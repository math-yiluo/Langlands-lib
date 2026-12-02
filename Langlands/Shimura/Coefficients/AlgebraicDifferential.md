# The differential of an algebraic representation of a similitude group

The module `Langlands.Shimura.Coefficients.AlgebraicDifferential` defines the differential of an
algebraic representation of the similitude group of an algebra with involution, by the
dual-number description of the Lie algebra of an algebraic group, and proves that it is a
homomorphism of Lie algebras compatible with the adjoint action.

## Setting

`R` is a commutative ring, `A` an `R`-algebra, `σ : AlgebraInvolution R A` an involution, and
`σ.Points S = {(x, c) ∈ (S ⊗_R A)^× × S^× : x σ(x) = c · 1}` the Library's group of points over a
commutative `R`-algebra `S` (module `Langlands.Shimura.Unitary.Adelic`). An algebraic
representation `ρ : σ.AlgebraicRepresentation W` on an `R`-module `W` (module
`Langlands.Shimura.Coefficients.Algebraic`) is a family of group homomorphisms
`ρ.act S : σ.Points S → Aut_S(S ⊗_R W)`, one for each commutative `R`-algebra `S` in the universe
of `R`, natural along `R`-algebra maps `S → T`.

## Source

Milne, *Algebraic Groups* (2017), 10.18–10.22, printed pp. 191–193. For an algebraic group `G`
over a field `k` and a `k`-algebra `R`, the Lie algebra over `R` is
`𝔤(R) = Ker(G(R[ε]) → G(R))`, `ε² = 0` (10.18), whose elements are written `e^{εX}`. For
`G = GL_V` it consists of the maps `id + εα`, `α ∈ End(V_R)`, acting on
`R[ε] ⊗ V = V_R ⊕ εV_R` by `(id + εα)(x + εy) = x + εy + εα(x)` (10.18, (58)). A homomorphism
`f : G → H` satisfies `f(e^{εX}) = e^{ε Lie(f)(X)}` (10.19, (59)), so for a representation
`ρ : G → GL_W` the differential `dρ = Lie(ρ)` is read off from `ρ(1 + εX) = id + ε dρ(X)`.
Moreover `Lie(f)(Ad(x) X) = Ad(f(x)) Lie(f)(X)` (10.21, (61)) and `Lie(f)` preserves brackets
(10.22).

The module follows this description for the similitude group of `σ`, with an arbitrary
commutative ring `R` and an arbitrary commutative `R`-algebra `S` in place of `k` and `R`. It
proves the bracket property directly, by differentiating the equivariance at the point
`1 + εX` over `S[ε]`, rather than through the adjoint representation as Milne does.

## The dual numbers

`DualRing S` is the ring of dual numbers `S[ε] = S ⊕ Sε`, `ε² = 0`. It is a type synonym of
Mathlib's `DualNumber S` that keeps only the commutative ring structure, the `S`-algebra structure
and, for an `R`-algebra `S`, the `R`-algebra structure through `S` (`instAlgebraBase`, with
`IsScalarTower R S S[ε]`). Mathlib's `DualNumber S` is a `TrivSqZeroExt` and carries further scalar
actions over an `R`-algebra `S`; on `S[ε] ⊗_R W` they do not unify with the actions used here, and
the synonym avoids them.

- `DualRing.eps` is `ε`; `DualRing.fst : S[ε] →ₐ[S] S` is `a + bε ↦ a`; `DualRing.snd` is the
  `S`-linear map `a + bε ↦ b`; `DualRing.mk a b = a + bε`; `DualRing.ext` says that an element is
  determined by `fst` and `snd`.
- `DualRing.inl : S →ₐ[R] S[ε]` and `DualRing.fstR : S[ε] →ₐ[R] S` are the inclusion and the
  projection as `R`-algebra maps.
- `DualRing.map f : S[ε] →ₐ[R] T[ε]`, `a + bε ↦ f(a) + f(b)ε`, for `f : S →ₐ[R] T`.
- `DualRing.scale c : S[ε] →ₐ[S] S[ε]`, `a + bε ↦ a + cbε` (Milne's action of `c` on `k[ε]` in
  10.11).

## First-order points

- `σ.dualInclusion : S ⊗_R A → S[ε] ⊗_R A` is the coefficient change along `S → S[ε]`.
- `σ.tangentPoint X c h`, for `X ∈ S ⊗_R A` and `c ∈ S` with `h : X + X* = c · 1`, is the point
  `(1 + εX, 1 + cε)` of `σ.Points S[ε]`, with inverse `(1 − εX, 1 − cε)`. It lies in the
  similitude group because `(1 + εX)(1 + εX)* = 1 + ε(X + X*) = 1 + cε`
  (`tangent_mem_similitudes`), and it maps to `1` in `σ.Points S` (`pointsMap_fstR_tangentPoint`):
  it is an element `e^{εX}` of Milne's kernel `Ker(G(S[ε]) → G(S))`.
- Identities among these points, all proved:
  - `tangentPoint_mul`: `(1 + εX)(1 + εY) = 1 + ε(X + Y)`;
  - `pointsMap_scale_tangentPoint`: rescaling `ε` by `a` carries `1 + εX` to `1 + ε(aX)`;
  - `pointsMap_map_tangentPoint`: a coefficient map `f : S → T` carries `1 + εX` to
    `1 + ε f(X)`;
  - `tangentPoint_conj`: conjugation by a point `g` over `S` carries `1 + εX` to
    `1 + ε gXg⁻¹`.

## The `ε`-decomposition of `S[ε] ⊗_R W`

The `S`-linear maps `dualIncl` (`s ⊗ w ↦ s ⊗ w`), `dualEps` (`s ⊗ w ↦ sε ⊗ w`) from `S ⊗_R W` to
`S[ε] ⊗_R W` and `dualFst`, `dualSnd` (`(a + bε) ⊗ w ↦ a ⊗ w`, resp. `b ⊗ w`) back exhibit
`S[ε] ⊗_R W = (S ⊗_R W) ⊕ ε(S ⊗_R W)`: `dualFst_dualIncl`, `dualSnd_dualIncl`, `dualFst_dualEps`,
`dualSnd_dualEps` and `dualIncl_dualFst_add_dualEps_dualSnd`. Multiplication by `ε` sends
`dualIncl y` to `dualEps y` and `dualEps y` to `0` (`eps_smul_dualIncl`, `eps_smul_dualEps`).

## The differential

For `ρ : σ.AlgebraicRepresentation W` and a commutative `R`-algebra `S` in the universe of `R`:

- `ρ.tangentDifferential X c h ∈ End_S(S ⊗_R W)` is `y ↦ dualSnd(ρ(1 + εX)(dualIncl y))`, the
  `ε`-coefficient of the action of the first-order point. Naturality along `S[ε] → S` shows that
  the constant coefficient is `y` (`dualFst_act_tangentPoint`), hence
  `ρ(1 + εX) y = y + ε dρ(X, c) y` (`act_tangentPoint_dualIncl`), Milne's (58); and
  `ρ(1 + εX)` fixes `ε(S ⊗_R W)` (`act_tangentPoint_dualEps`).
- Properties, all proved:
  - `tangentDifferential_add`: `dρ(X + Y, c + d) = dρ(X, c) + dρ(Y, d)`, from
    `tangentPoint_mul`;
  - `tangentDifferential_smul`: `dρ(aX, ac) = a dρ(X, c)`, from naturality along
    `DualRing.scale a`;
  - `tangentDifferential_map`: naturality in `S`, `dρ(f X, f c) ∘ (f ⊗ 1) = (f ⊗ 1) ∘ dρ(X, c)`
    for `f : S →ₐ[R] T`;
  - `tangentDifferential_conj`: equivariance,
    `dρ(gXg⁻¹, c)(ρ(g) y) = ρ(g)(dρ(X, c) y)` for a point `g` over `S` (Milne's (61) for `ρ`);
  - `tangentDifferential_commutator`:
    `dρ(XY − YX, 0) = dρ(X, c) dρ(Y, d) − dρ(Y, d) dρ(X, c)`. The proof applies the
    equivariance over `S[ε]` to the point `g = 1 + εX`, which conjugates `Y` to
    `Y + ε(XY − YX)`, and compares `ε`-coefficients using additivity, linearity in `ε` and
    naturality along `S → S[ε]`.
- `ρ.differential S hS`, for `hS : Function.Injective (algebraMap S (S ⊗_R A))`, is the map
  `X ↦ dρ(X, c_X)` on the Lie algebra `(σ.baseChange S).similitudeLieAlgebra =
  {X ∈ S ⊗_R A : X + X* ∈ S · 1}` (module `Langlands.Shimura.Unitary.SimilitudeLieAlgebra`), where
  `c_X = (σ.baseChange S).lieMultiplier hS X` is the scalar with `X + X* = c_X · 1`, unique because
  of `hS`. By the properties above it is a homomorphism of Lie algebras over `S` into
  `Module.End S (S ⊗_R W)` with the commutator bracket. `act_tangentPoint_differential` restates
  `ρ(1 + εX) y = y + ε dρ(X) y`, and `differential_pointsAdjoint` is the equivariance
  `dρ(Ad(g) X)(ρ(g) y) = ρ(g)(dρ(X) y)` for `g ∈ σ.Points S`, with `Ad = σ.pointsAdjoint S`
  (`pointsAdjoint_coe`: `Ad(g) X = gXg⁻¹`).

The hypothesis `hS` is what makes `X` determine its multiplier; without it the module still
provides `tangentDifferential` on pairs `(X, c)`, which is the tangent space of the similitude
group at `1` described in `SimilitudeLieAlgebra.md`.

## Change of the base field

For a field `L` with `[Algebra ℚ L]` and a commutative ring `S` that is both a `ℚ`-algebra and an
`L`-algebra, `towerLie σ L S` is the Lie algebra homomorphism over `S` from
`(σ.baseChange S).similitudeLieAlgebra ⊆ S ⊗_ℚ A` to
`((σ.baseChange L).baseChange S).similitudeLieAlgebra ⊆ S ⊗_L (L ⊗_ℚ A)` induced by the Library's
`towerMap` (`s ⊗ a ↦ s ⊗ (1 ⊗ a)`, module `Langlands.Shimura.Coefficients.Algebraic`).
`towerLie_pointsAdjoint` shows that it intertwines the adjoint actions along `σ.towerPoints L S`.
It is used to apply the differential of a representation of the group over `L` to elements of
the Lie algebra of the rational group.
