# Proof of the Tate rank of a semiabelian variety over an algebraically closed field

This module proves the published statement
`Langlands.AbelianScheme.SplitSemiabelianTateRankStatement` from
`Langlands.AbelianScheme.SplitSemiabelianTateRankStatement`. The theorem is

```lean
theorem Langlands.AbelianScheme.splitSemiabelianTateRank :
    SplitSemiabelianTateRankStatement.{u}
```

Let `k` be an algebraically closed field, `ℓ` a prime with `(ℓ : k) ≠ 0`, `G` a commutative
group scheme over `Spec k` that is smooth of relative dimension `n`, and
`P : SplitSemiabelianPresentation G`, presenting `G` as an extension of the abelian scheme
`B = P.quotient` by the split torus `T = 𝔾_m^μ` with `μ = P.torusRank`. Then the rational
`ℓ`-adic Tate module `V_ℓ(G) = GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 _)) ℓ`
is finite-dimensional over `ℚ_ℓ` and `finrank V_ℓ(G) + μ = 2 n`. The statement and its
imports are unchanged. The proof adds no hypotheses and uses no `sorry` and no new axioms.
The helper declarations are in the namespace
`Langlands.AbelianScheme.SplitSemiabelianTateRank`.

## Route

The proof follows SGA 7 I, Exposé IX, (2.1.8)–(2.1.11) (Grothendieck, *Modèles de Néron et
monodromie*, Lecture Notes in Mathematics 288, 1972), cited by the statement module, with
unipotent rank zero. Write `α` for the dimension of `B`. The proof shows:

1. `n = μ + α` (SGA 7 IX (2.1.9)–(2.1.10) with `λ = 0`);
2. for every `m`, the torsion group `G(k)[ℓ^m]` is free of rank `μ + 2α` over `ℤ/ℓ^m`;
3. the Library's freeness criterion then gives `T_ℓ(G) ≅ ℤ_ℓ^(μ + 2α)` and
   `finrank V_ℓ(G) = μ + 2α = 2n - μ`.

Step 2 is the level-wise form of the exact sequence (2.1.8)
`0 → T(k)[ℓ^m] → G(k)[ℓ^m] → B(k)[ℓ^m] → 0` together with the ranks (2.1.11) of its outer
terms. The proof works with these finite levels and does not form the limit sequence of
Tate modules.

## The dimension relation

- `exists_open_smoothOfRelativeDimension`: near any point of its source, a smooth morphism
  is smooth of a fixed relative dimension on an open subscheme. It takes the affine chart of
  `Smooth.exists_isStandardSmooth`, on which the ring map is standard smooth with a
  presentation of some dimension `d`, and transports `RingHom.IsStandardSmoothOfRelativeDimension d`
  along `arrowResLEAppIso`.
- `smoothOfRelativeDimension_of_iso` and `smoothOfRelativeDimension_ι_comp`: relative
  dimension transfers along isomorphisms over the base and restricts to open subschemes.
- `smoothOfRelativeDimension_splitTorus`: the split torus `𝔾_m^I` over a field is smooth of
  relative dimension `|I|`. It is smooth with connected underlying space
  (`isSplitTorus_splitTorus`), so it has some relative dimension `r`
  (`Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension`), and `r` is the dimension
  of its Lie algebra (`Lie.dimension_eq_of_smoothOfRelativeDimension`), which is `|I|`
  (`splitTorus.finrank_lieKernel`).
- `kernelGrpIso` reads `P.torusIso` as an isomorphism of group objects from the kernel of the
  quotient map to the split torus, and `kernel_smoothOfRelativeDimension` concludes that the
  kernel `K` of `q = P.quotientMap` is smooth of relative dimension `μ`.
- `relativeDimension_eq`: if `G` has relative dimension `n` and `B` has relative dimension
  `α`, then `n = μ + α`. To compare the dimensions, the proof uses a smooth chart of `q` at
  the image of the unit point `y` of `K`: by `exists_open_smoothOfRelativeDimension` there is
  an open `W ⊆ G` containing that image on which `q` is smooth of some relative dimension
  `d`. On `W`, the structure
  morphism of `G` is smooth both of relative dimension `n` and of relative dimension
  `d + α` (as `q` followed by the structure morphism of `B`), so `n = d + α` by
  `GroupScheme.RelativeRoot.relativeDimension_eq`. The kernel square of `q`
  (`kernel_isPullback_scheme`), pasted with the restriction square of `W`, shows that the
  preimage of `W` in `K`, a nonempty open containing `y`, is smooth of relative dimension `d`
  over `k`; it is also of relative dimension `μ`, so `d = μ`.

## Torsion points of the torus

The points are taken at the base point `basePoint k = Over.mk (𝟙 (Spec k))`.

- `kernelUnitsEquiv`: the `k`-points of `K` are the families `ULift (Fin μ) → kˣ`, through
  `kernelGrpIso`, `splitTorus.pointsEquiv` and `Scheme.ΓSpecIso`.
- `levelPiEquiv`: whenever the points of a commutative group scheme at `T` are identified with
  families of units of a ring `R`, its `N`-torsion points are the families of `N`-th roots of
  unity, `Level H T N ≃+ (I → TateTwist.Level R N)`.
- `rankOneEquiv`: for a primitive `ℓ`-th root of unity `ζ` in a separably closed field `Ω`
  with `ℓ` invertible, `a ↦ a • TateTwist.RankOne.generator hζ m` is a `ℤ/ℓ^m`-linear
  isomorphism `ℤ/ℓ^m ≅ μ_{ℓ^m}(Ω)` (`TateTwist.RankOne.eq_zero_of_zmod_smul_generator` and
  `TateTwist.RankOne.exists_zmod_smul_generator`).
- `kernel_level_linearEquiv`: hence `K(k)[ℓ^m] ≅ (ℤ/ℓ^m)^μ`; the root `ζ` comes from
  `HasEnoughRootsOfUnity.exists_isPrimitiveRoot`.
- `kernel_pow_surjective`: every `k`-point of `K` is an `N`-th power for `N > 0`, since every
  unit of the algebraically closed field `k` has an `N`-th root (`IsAlgClosed.exists_pow_nat_eq`).

## The exact sequence of torsion levels

For every `N`, with the level maps `levelMap` induced by `kernelι q` and by `q`:

- `levelMap_kernelι_injective`: the inclusion of the kernel is injective on `N`-torsion,
  since `kernelι q` is a monomorphism;
- `levelMap_exact`: a point of `G(k)[N]` that maps to `1` in `B` factors through the kernel
  (`kernelPointsEquiv`), and the factorization is again `N`-torsion;
- `levelMap_quotient_surjective`, for `N > 0`: given `b ∈ B(k)[N]`, the underlying morphism
  of `q` is smooth and surjective, so `b` lifts to a point `g ∈ G(k)`
  (`Langlands.exists_point_lift_of_locallyOfFiniteType_surjective`, for `k` algebraically
  closed). Then `g^N` lies in the kernel, so `g^N = t` for a point `t` of `K`; choose `s`
  with `s^N = t` (`kernel_pow_surjective`). The point `g · s⁻¹` still maps to `b` and is
  `N`-torsion, as `G(k)` is commutative.

## The rank of the abelian quotient

- `dimension_quotient_exists`: `B` is smooth over `k` and its underlying space is connected
  (`GeometricallyConnected.connectedSpace_of_subsingleton`), so it has some relative
  dimension `α`.
- `quotient_level_linearEquiv`: `B(k)[ℓ^m] ≅ (ℤ/ℓ^m)^(2α)` by
  `Langlands.AbelianScheme.Tate.geometricTorsionRank` applied at the identity point of
  `Spec k`; `ℓ^m` is a unit in `Γ(Spec k, ⊤)` because it is a unit in `k`.

## Assembly

- `nonempty_linearEquiv_of_exact`: in a short exact sequence `0 → A → B → C → 0` of modules
  over a commutative ring `R` with `A ≅ R^a` and `C ≅ R^c`, one has `B ≅ R^(a + c)`. The free
  module `C` is projective, so the surjection onto `C` has a section
  (`Module.projective_lifting_property`), and the sequence splits
  (`Function.Exact.splitSurjectiveEquiv`).
- `level_linearEquiv`: applied to the sequence of `ℓ^m`-torsion levels, read as `ℤ/ℓ^m`-linear
  maps, it gives `G(k)[ℓ^m] ≅ (ℤ/ℓ^m)^(μ + 2α)` for every `m`.
- `splitSemiabelianTateRank`: these isomorphisms give the cardinalities
  `|G(k)[ℓ^m]| = (ℓ^m)^(μ + 2α)`. Then
  `GroupScheme.Tate.PrimeAdic.integral_linearEquiv_of_level` gives
  `T_ℓ(G) ≅ ℤ_ℓ^(μ + 2α)`, and `GroupScheme.Tate.PrimeAdic.rational_finrank_of_linearEquiv`
  gives that `V_ℓ(G)` is finite-dimensional of dimension `μ + 2α`. With `n = μ + α` from
  `relativeDimension_eq`, `(μ + 2α) + μ = 2n`.
