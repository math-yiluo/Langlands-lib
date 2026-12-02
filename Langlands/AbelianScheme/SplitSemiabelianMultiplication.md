# Multiplication by a positive integer on an extension of an abelian variety by a split torus

This module proves that multiplication by a positive integer `n` on a commutative group scheme
`G` over a field `k` has finite kernel and is locally quasi-finite, when `G` is separated,
locally of finite type, and carries a `SplitSemiabelianPresentation`: an extension of an
abelian variety by a split torus. It also records two small identities used with it. It
contains no `sorry` and no new axioms.

## Mathematical content

Let `G` be a commutative group scheme over `k` with a surjective smooth homomorphism
`q : G ⟶ B` onto an abelian variety `B` whose kernel `T` is isomorphic to a split torus
`𝔾_m^r` (the structure `SplitSemiabelianPresentation` of
`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`). Suppose `G` is
separated and locally of finite type over `k`, and let `n > 0`.

**The kernel of `[n]` is finite.** Let `K = G[n]` be the kernel of multiplication by `n`.

1. `B[n]` is finite: multiplication by `n` on `B` is finite (Milne, *Abelian Varieties*,
   Theorem 8.2; the Library's `fieldMultiplicationIsogeny`), so the preimage of the identity
   point is a finite set of points.
2. `T[n]` is finite: a split torus is diagonalizable, hence of multiplicative type, and the
   `n`-torsion of a group of multiplicative type is finite over the base
   (`IsMultiplicativeType.torsion_isFinite`).
3. The restriction `c : K ⟶ B` of `q` has kernel `K ∩ T = T[n]`. On points: a point of the
   kernel of `c` lies in `T` and is killed by `n`, so it is a point of `T[n]`. Hence the kernel
   of `c` has finitely many points, and, being locally of finite type and quasi-compact over
   `k`, it is finite over `k`.
4. `c` maps `K` into `B[n]`, since `q` commutes with multiplication by `n`. A homomorphism with
   finite kernel has finite fibres through the points of its image. So `K` is covered by
   finitely many finite fibres of `c` and has finitely many points; again it is finite over
   `k`.

**`[n]` is locally quasi-finite.** A homomorphism of group schemes that is locally of finite
type and has finite kernel is locally quasi-finite: after base change to the residue field of
a point `x`, the fibre through `x` becomes a translate of the base-changed kernel, so it is
finite. This is the Library's
`HomIsogeny.locallyQuasiFinite_of_finite_kernel`. Multiplication by `n` is locally of finite
type because `G` is locally of finite type over `k`.

This is the standard argument that an extension of an abelian variety by a torus has finite
`n`-torsion (finite `B[n]` and `T[n]`, Milne, *Abelian Varieties*, Theorem 8.2, together with
the finiteness of torsion in tori), carried out on underlying points.

## Declarations

Namespace `Langlands.AbelianScheme.SplitSemiabelianMultiplication`.

- `apply_eq_of_comp_eq h x`: for scheme morphisms with `f ≫ g = f' ≫ g'`, `g (f x) = g' (f' x)`
  on points.
- `groupHom_nsmul_id G n`: for a commutative group scheme `G` over any base,
  `CommGroupScheme.groupHom (n • 𝟙 G) = multiplication G.toGrp (n : ℤ)`. Multiplication by `n`
  in the additive notation for homomorphisms of commutative group schemes is the Library's
  `multiplication` on the underlying group object.
- `isSplitTorus_kernel P`: for `P : SplitSemiabelianPresentation G`, the kernel of the quotient
  map is a split torus (`IsSplitTorus`).
- `isFinite_kernel_multiplication P n hn`: with `[IsSeparated G.X.hom]` and
  `[LocallyOfFiniteType G.X.hom]`, for `0 < n`,
  `IsFinite (GroupScheme.kernel (multiplication G.toGrp (n : ℤ))).X.hom`.
- `locallyQuasiFinite_multiplication P n hn`: under the same hypotheses,
  `LocallyQuasiFinite (multiplication G.toGrp (n : ℤ)).hom.hom.left`.

## Proofs

`apply_eq_of_comp_eq` rewrites with `Scheme.Hom.comp_apply`. `groupHom_nsmul_id` unfolds the
additive structure on homomorphisms of commutative group schemes (`Additive` of the
multiplicative group of homomorphisms) and uses `toMul_nsmul` and `zpow_natCast`.
`isSplitTorus_kernel` takes the inverse of `P.torusIso` as the isomorphism from the kernel to
the split torus on `ULift (Fin P.torusRank)`.

`isFinite_kernel_multiplication`. Write `m` for multiplication by `n` on `G`, `K` for its
kernel, `q` for the quotient map, `c = kernelι m ≫ q`, `T` for the kernel of `q` and `mT` for
multiplication by `n` on `T`, viewed as a group of multiplicative type through
`IsMultiplicativeType.of_isDiagonalizable` applied to `isSplitTorus_kernel P`.

- `T[n]` is finite over `k` by `RelativeMultiplicativeType.IsMultiplicativeType.torsion_isFinite`, so it has finitely many
  points (`HomIsogeny.finite_points_over_field`).
- Every point `p` of the kernel of `c` maps, in `G`, into the image of `T[n]`. The point of `G`
  maps to the identity of `B`, so it comes from a point `t` of `T`
  (`Scheme.exists_preimage_of_isPullback` for the kernel square `kernel_isPullback_scheme q`).
  By `multiplication_naturality` for the inclusion of `T`, `mT t` and the identity of `T` have
  the same image in `G`; the inclusion is a closed embedding, so `mT t` is the identity point,
  and `t` comes from a point of `T[n]` by the kernel square for `mT`.
- The map from the kernel of `c` to `G` is injective (a composite of closed embeddings), so the
  kernel of `c` has finitely many points. It is locally of finite type and quasi-compact over
  `k`, so it is finite over `k` by `isFinite_hom_of_finite_left`.
- The preimage `SB` of the identity point under multiplication by `n` on `B` is finite
  (`Scheme.Hom.finite_preimage` for the finite morphism from `fieldMultiplicationIsogeny`). By
  `multiplication_naturality q` and the kernel square for `m`, `c` maps every point of `K`
  into `SB`. Each fibre of `c` through a point of its image is finite
  (`HomIsogeny.finite_preimage_image_point`, using the finiteness of the kernel of `c`), so
  `c⁻¹ SB`, which is all of `K`, is finite. Then `isFinite_hom_of_finite_left` applies to `K`.

`locallyQuasiFinite_multiplication`: `m` is locally of finite type, because its composite
with the structure morphism of `G` is (`locallyOfFiniteType_of_comp`). Then
`HomIsogeny.locallyQuasiFinite_of_finite_kernel` applies with the finite kernel.

## Sources

J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry* (1986), corrected version of
January 2, 2022: Theorem 8.2, p. 13 (multiplication by a positive integer on an abelian
variety is an isogeny), used through `fieldMultiplicationIsogeny`. The finiteness of `G[n]`
for an extension of an abelian variety by a torus is a standard consequence of this and of the
finiteness of torsion in tori; the module's route through finite sets of points is internal.
