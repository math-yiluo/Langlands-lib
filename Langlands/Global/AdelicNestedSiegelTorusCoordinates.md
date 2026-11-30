# Siegel torus coordinates on a standard Levi

Let `fam` be a standard parabolic family of `G` with maximal split torus `T`, and
`J` a standard index with Levi `M = M_J`. The torus `T` is also a maximal split
torus of `M`, with the same cocharacter. Fix a Siegel algebraic setup for `G`
(positive torus `T₀ ⟶ T`) and one for `M` (positive torus `T₁ ⟶ T`).

`NestedSiegelTorusCoordinatesStatement` asserts: for every threshold `t`, every
`z` in the canonical positive split centre of `G` and every `a` in the weak
simple-root chamber of `G` of threshold `t`, there are `z_M` in the canonical
positive split centre of `M` and `b` in the weak simple-root chamber of `M` of
threshold `t` such that

\[
z\,a = z_M\,b \quad\text{in } G(\mathbb A), \qquad
\bigl\|\delta_{P_J}^{1/2}(z_M b)\bigr\|\;\sqrt{\delta_M(b)} = \sqrt{\delta_G(a)} .
\]

Here `a` and `b` stand for their images under the positive maps of the two setups,
`δ_G` and `δ_M` are the Siegel moduli `siegelModulus` of `G` and of `M`, and
`δ_{P_J}^{1/2}` is `fam.halfModulus J` at the image of `z_M b` in `P_J`.

## Proof

Both `z` and `a` come from `T`, so `z a` is the image of a point `s` of the
positive part of `T(𝔸)`. The setup of `M` includes a split central torus `Z₁` of
`M` whose product with `T₁` maps onto `T`. Hence `s` factors as a positive point
`z₁` of `Z₁` times a positive point `b` of `T₁`
(`hasPositiveProductFactorization_of_surjective_product`), and `z_M` is the image
of `z₁`. Each simple root of `M`
is a simple root of `G` belonging to `J`, and it is trivial on the split centre of
`G` and on that of `M` (`root_restrict_eq_zero_of_isCentral`). Its logarithm at `b`
therefore equals its logarithm at `a`, and `b` satisfies the chamber inequalities
of `M` with the same threshold (`mem_weakSimpleRootChamber_iff_log`).

For the moduli, `nestedParabolicHalfModulus` for the minimal index inside `J` gives,
at every point of `T(𝔸)`, the half modulus of the minimal parabolic of `G` as the
product of the half modulus of `P_J` and the half modulus of the minimal parabolic
of `M` (`halfModulus_bot_torus_product`). A half modulus is trivial on central
points, and on the positive torus of a Siegel setup the half modulus of the minimal
parabolic is the square root of the Siegel modulus
(`halfModulus_bot_eq_siegelSqrt`); the private lemma
`halfModulus_bot_map_central_mul` combines the two for `G` and for `M`. Taking
norms gives the stated product.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107:
the relative Eisenstein series `E^Q_P` is characterized on `M_Q K` by an Eisenstein
series of the Levi `M_Q` in (4.1), §4.1, p. 16, and the proof of Proposition 4.1,
§4.2, p. 17, applies growth bounds on Siegel sets through (4.1) and (4.2). To
transfer a bound on a Siegel set of `M_Q` to a Siegel set of `G` one needs the
comparison of torus coordinates and of the factors `δ^{1/2}` proved here. The
comparison is not stated in the source; it is derived from the Library's Siegel
setups and the half-modulus identity of `AdelicNestedParabolicHalfModulus`.
