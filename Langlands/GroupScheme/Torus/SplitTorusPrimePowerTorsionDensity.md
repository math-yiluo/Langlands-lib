# Density of prime-power torsion in a split torus over an algebraically closed field

The module `Langlands.GroupScheme.Torus.SplitTorusPrimePowerTorsionDensity` defines the locus
of `ℓ`-power torsion `k`-points of a group scheme over a field, records how it behaves under
homomorphisms and translations, and proves that it is dense in a split torus `𝔾_m^I` over an
algebraically closed field `k` when `ℓ` is a prime invertible in `k`. All declarations are in
the namespace `Langlands.GroupScheme.PrimePowerTorsionLocus`.

## The torsion locus

```lean
def torsionLocus (G : Grp (Over (Spec (CommRingCat.of k)))) (ℓ : ℕ) : Set G.X.left :=
  {x | ∃ (n : ℕ) (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X),
    s ^ (ℓ ^ n) = 1 ∧ s.left (default : Spec (CommRingCat.of k)) = x}
```

For a group scheme `G` over a field `k`, `torsionLocus G ℓ` is the set of underlying points
of the `k`-points `s` of `G` with `s ^ (ℓ ^ n) = 1` for some `n` (the group law on `k`-points
written multiplicatively). The point of `Spec k` is its unique point `default`. For an
abelian scheme this is the same set as `Langlands.AbelianScheme.Tate.PrimePowerTorsion.locus`.

- `mapsTo_torsionLocus`, `mapsTo_closure_torsionLocus`: a homomorphism `f : G ⟶ H` maps the
  torsion locus of `G`, and its closure, into the torsion locus of `H` and its closure.
- `dense_torsionLocus_of_surjective`: if `f` is surjective on underlying points and the
  torsion locus of `G` is dense, so is that of `H`.
- `mulRight_apply`: right translation `GrpObj.mulRight t` by a `k`-point `t` sends the point
  of a `k`-point `s` to the point of `s * t`.
- `mulRight_mapsTo_closure`: in a commutative group scheme, right translation by a `k`-point
  killed by a power of `ℓ` maps the closure of the torsion locus into itself (the product of
  two `ℓ`-power torsion points is `ℓ`-power torsion, and translation is continuous).

## Laurent polynomials at roots of unity

- `primePowerTorsion M ℓ`: the subgroup of elements of a commutative group `M` killed by
  some power of `ℓ`.
- `exists_lev_ne_zero_of_primePowerTorsion`: over an algebraically closed field `k` with
  `(ℓ : k) ≠ 0`, `ℓ` prime, a nonzero Laurent polynomial `F` in variables indexed by a finite
  type `I` (an element of `AddMonoidAlgebra k (I →₀ ℤ)`) does not vanish at every family
  `t : I → kˣ` of `ℓ`-power roots of unity; here `TorusDensity.lev k t` is evaluation at `t`.
  Proof: the monomials `m ↦ t ^ m` restricted to the subgroup `H` of `ℓ`-power torsion
  families are characters `H →* k`, pairwise distinct because for `m ≠ m'` with
  `e = m i - m' i ≠ 0` a primitive `ℓ^|e|`-th root of unity `ζ` placed at coordinate `i`
  separates them (`ζ^e ≠ 1` since `|e| < ℓ^|e|`). Distinct characters are linearly
  independent (Dedekind's lemma, `linearIndependent_monoidHom`), so a Laurent polynomial
  vanishing on `H` has zero coefficients.

## Density

```lean
theorem dense_torsionLocus_splitTorus (I : Type u) [Fintype I] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) : Dense (torsionLocus (splitTorus (Spec (CommRingCat.of k)) I) ℓ)
```

Proof: transport along the Library's Laurent model `splitTorus.laurentIso`, whose underlying
scheme is `Spec k[ℤ^I]`. A nonempty open set contains a basic open `D(F)` with `F ≠ 0`. By the
previous lemma there is an `ℓ`-power torsion family `t` with `F(t) ≠ 0`; the corresponding
`k`-point of the Laurent model (`splitTorus.laurentAffinePointsEquiv`, with underlying morphism
`Spec` of evaluation at `t` by `TorusDensity.laurent_point_left`) lies in `D(F)` and is killed
by `ℓ^n` together with `t`, and so is its image in `𝔾_m^I`.
