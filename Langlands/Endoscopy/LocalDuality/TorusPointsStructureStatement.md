# Maximal tori of `G_K` on `K`-points

`Langlands.Endoscopy.LocalDuality.TorusPointsStructureStatement : Prop`
collects the structure of the maximal tori of an affine algebraic group over
an algebraically closed field of characteristic `0`, read on `K`-points, that
the proof of the theorem of Borel–Serre uses (J.-P. Serre, *Galois
cohomology*, Springer 1997, III §4.3, proof of Theorem 4 and of Lemma 6). It
is a derived statement: no single theorem of the sources has this form, and
each clause is a standard fact listed below.

## Setting

`F` is a field of characteristic `0` and `K` a separable closure of `F` (an
algebraic closure, as `F` is perfect). `G` is an affine group scheme locally
of finite type over `Spec F` (`IsAffineHom G.X.hom`,
`LocallyOfFiniteType G.X.hom`), `G(K) = G.affinePoints (CommAlgCat.of F K)`,
and `σ • x` is the Galois action of `σ : K ≃ₐ[F] K` on `G(K)`.

## Conclusion

There is a normal subgroup `G0` of `G(K)` with `σ • x ∈ G0` for all `σ` and
`x ∈ G0`, such that for every commutative group scheme `S` over `Spec K`,
every `j : S → G_K` (to `GaloisPointComparison.baseChanged F K G`) with
`IsMaximalTorus j`, and the image `T ⊆ G(K)` of `S(K)` (that is,
`x ∈ T ↔ ∃ s, GaloisPointComparison.baseChangeCoeffEquiv F K G
(rationalPoints.map j s) = x`):

1. `T ≤ G0` and `T` is commutative;
2. (conjugacy) for every other maximal torus `j'` with image `T'` of its
   `K`-points there is `g ∈ G0` with `x ∈ T' ↔ g x g⁻¹ ∈ T` for all `x`;
3. there is a subgroup `U` of `G(K)` with `U ≤ G0`, every element of `U`
   commuting with every element of `T`, such that every `x ∈ G0` commuting
   with all of `T` is `t v` with `t ∈ T`, `v ∈ U`, and `T ∩ U = 1`;
4. the quotient of the normalizer `Subgroup.normalizer (T : Set _)` of `T` in
   `G(K)` by its subgroup `Subgroup.centralizer (T : Set _) ⊓ G0` is finite;
5. `U` is nilpotent (`Group.IsNilpotent U`) and `v ↦ vⁿ` is a bijection of `U`
   for every natural number `n ≠ 0`;
6. `T` is divisible and `{t ∈ T | tⁿ = 1}` is finite for every `n ≠ 0`.

## Mathematical origin

By Cartier's theorem `G` is smooth; `G0 = G°(K)` for the identity component
`G°`, which is defined over `F`, normal, and of finite index. Let `T` be (the
`K`-points of) a maximal torus of `G_K`; references are to A. Borel, *Linear
algebraic groups*, 2nd ed., Springer 1991.

* A torus is connected, so `T ≤ G°(K)`; maximal tori of `G°` are conjugate
  under `G°(K)` (Borel, 11.3 Corollary (1), printed p. 148), which gives
  item 2.
* The centralizer `C = Z_{G°}(T)` is connected (Borel, 11.12 Corollary,
  printed p. 152) and nilpotent (Borel, 11.7 Corollary, printed p. 150), so
  `C = T × C_u` with `C_u` its unipotent part (Borel, 10.6 Theorem, printed
  p. 137). As `K` is algebraically closed and `T(K)` is dense in `T`, the
  centralizer of `T(K)` in `G°(K)` is `C(K) = T(K) × C_u(K)`; take
  `U = C_u(K)`. This gives item 3 and the nilpotency of `U`.
* In characteristic `0` the exponential map identifies a unipotent group with
  its Lie algebra as a variety, with `vⁿ = exp(n log v)`; hence `v ↦ vⁿ` is
  bijective on `U` for `n ≠ 0`.
* The normalizer of `T(K)` is `N_G(T)(K)`. The Weyl group
  `N_{G°}(T) ⧸ Z_{G°}(T)` is finite by rigidity of tori, and
  `N_G(T) ⧸ N_{G°}(T)` embeds in the finite group `G ⧸ G°`; this is item 4.
* `T(K) ≅ (Kˣ)^r` with `K` algebraically closed of characteristic `0` gives
  item 6: `Kˣ` is divisible and has `n` elements of order dividing `n`.

The module states the proposition and does not prove it.
