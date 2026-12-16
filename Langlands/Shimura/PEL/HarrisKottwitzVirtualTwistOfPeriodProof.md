# The prime-local twist determined by the crystalline period image: proof

The module `Langlands.Shimura.PEL.HarrisKottwitzVirtualTwistOfPeriodProof`
proves `VirtualTwistOfPeriodImageStatement` (module
`Langlands.Shimura.PEL.HarrisKottwitzVirtualTwistOfPeriodStatement`), the
converse of `FiniteSource.period`:

- `virtualTwistOfPeriodImage_of_reflections` and its alias
  `virtualTwistOfPeriodImage_of` derive the statement from two reflection
  statements, `DieudonneRealization.IntegralReflectionStatement.{0}`
  (a rational map of `p`-divisible groups whose rational Dieudonné map
  preserves the integral Dieudonné modules is an actual homomorphism) and
  `PDivisibleGroupPrimeLocalReflectionStatement.{0}` (a rational homomorphism
  of abelian schemes whose map of `p`-divisible towers is integral is
  prime-local);
- `virtualTwistOfPeriodImage : VirtualTwistOfPeriodImageStatement` supplies
  these with the Library theorems
  `DieudonneRealization.exists_ofHom_of_rationalMap_integral` and
  `AbelianScheme.pDivisibleGroupPrimeLocalReflection`.

## Mathematical content

Let `k` be a perfect field of characteristic `p`, `B` an abelian scheme over
`Spec k`, `B' = B^{(p^r)}` its pullback along the `r`-th power `φ` of the
absolute Frobenius, and `F : B ⟶ B'` the `r`-th relative Frobenius. Write `M`
and `N` for the contravariant Dieudonné modules of `B[p^∞]` and `B'[p^∞]`,
and `I ⊆ M ⊗ Q(W(k))` for the Witt lattice `1 ⊗ M`. Let `π` be a rational
self-isomorphism of `B` with `F^r(I) = π^*(I)`.

Since `F` is an isogeny, it gives a rational isomorphism `i : B ≅ B'` whose
forward map is the rational image of `F` (`IsIsogeny.rationalIso`). Put `u = π ∘ i⁻¹ : B' → B` and
`u' = i ∘ π⁻¹ : B → B'` in the rational category (`∘` is composition of
maps, applied right to left).

1. By `abelianPull_period`, the image of `M` under `F^r` equals the image of
   `N` under the integral Dieudonné pullback `F^*`. Combined with the
   hypothesis `F^r(I) = π^*(I)` and functoriality of the rational pullback,
   this shows that `u^*` carries `1 ⊗ M` into `1 ⊗ N` and that `u'^*` carries
   `1 ⊗ N` into `1 ⊗ M`.
2. The Dieudonné reflection turns the tower maps of `u` and `u'` into actual
   homomorphisms of `p`-divisible groups, and the `p`-divisible reflection then
   gives prime-local homomorphisms `g : B' → B` and `g' : B → B'` whose
   rational images are `u` and `u'`.
3. The map from prime-local to rational homomorphisms is injective over any
   base: the group of homomorphisms of abelian schemes is torsion free
   (`Tate.hom_nsmul_injective_of_pos`), and `ℤ_(p) → ℚ` stays injective after
   tensoring with a torsion-free, hence flat, `ℤ`-module. Since `u` and `u'`
   are mutually inverse, so are `g` and `g'`; they form the prime-local
   isomorphism `w : B' ≅ B`.
4. The virtual Frobenius of `w` is the prime-local homomorphism `g ∘ F`.
   Its rational image is `u ∘ i = π ∘ i⁻¹ ∘ i = π`.

## Implementation notes

The private lemmas `pull_comp`, `pull_id` and `pull_inv_hom` express
functoriality of the rational Dieudonné pullback `VirtualDieudonne.pull`,
`pull_homToHom0` identifies the pullback of an actual homomorphism on the
integral lattice with `abelianPull`, and `rationalFrobenius_iterate_tmul`
computes iterates of the rational Frobenius on pure tensors `1 ⊗ x`.
