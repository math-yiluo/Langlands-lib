# Norm associated Haar measures on regular centralizers at a split chart

Let `c : UnramifiedChart σ (rationalPrimePlace p) n` be an unramified chart
of a unitary similitude group `G` (`E` totally real, `K` a CM quadratic
extension of `E`, `A` a central simple `K`-algebra with an involution `σ`
of the second kind, finite-dimensional over `ℚ`). Let
`D : TestDatum c θ nfun j` be a test datum, with unramified extension
`L = D.extension.field` of `ℚ_p = BaseField p` of degree
`l = localDegree p θ nfun * j`, arithmetic Frobenius `φ`, scalar extension
`ι = D.extension.baseMap : ℚ_p → L` and embedding `E_L` of `L` into `ℚ̄_p`.
The extension group is `G(L) = D.ExtensionPoints`, with the Frobenius twist
`D.twist`, the scalar extension of points `s ↦ s_L = D.extendPoints s`, and
the ordered norm `D.norm δ = δ · φ(δ) ⋯ φ^{l-1}(δ)`.

The module proves Part 4 of the regular case of Kottwitz's matching
(`TangentHaarNormAssociatedAt`, in `KottwitzSplitChartRegularParts`) when
every place of `E` above `p` splits in `K`:

> `tangentHaarNormAssociatedAt_of_split hsplit D hreg`: let
> `hsplit : IsSplitAbovePrime E K p` and let `gamma ∈ G(ℚ_p)` be regular
> semisimple (`hreg : IsRegularSemisimple D.geometric gamma`). Let `V` be a
> tangent volume at `gamma` (`CentralizerTangentVolume`, in
> `KottwitzOrbitalCentralizer`), `x` stably conjugate to `gamma`, and
> `δ ∈ G(L)` with `D.IsNormOf gamma δ`. If `mx` is a Haar measure on the
> centralizer of `x` with `V.AssociatedOrdinaryHaar x mx` and `md` a Haar
> measure on the `φ`-twisted centralizer of `δ` with
> `V.AssociatedTwistedHaar D δ md`, then `IsNormAssociatedHaar D x δ mx md`:
> some `y ∈ G(L)` has `y⁻¹ N(δ) y = x_L`, and the image of `md` under
> `g ↦ y⁻¹ g y` equals the image of `mx` under `t ↦ t_L`.

The two normalizations are those of `KottwitzOrbitalCentralizer`. A measure
is normalized by `V` when it is a left and right invariant Haar measure and
there are a geometric conjugator `g` of the point (for `δ`: of the geometric
image of `N(δ)`) to `gamma`, a tangent basis `b` of the centralizer, and a
matrix `M` over `ℚ̄_p` of determinant one with
`transportTangent e g (b i) = ∑ k, M k i • transportTangent ē 1 (V.basis k)`,
such that the Cayley box of `b` at every high level `m` has measure
`V.scale · p^{-m · V.dimension}`.

The isomorphism between the two centralizers is the split-prime form of the
classical fact that the twisted centralizer of `δ` is an inner form of the
centralizer of its norm (Arthur and Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter 1, proof of
Lemma 1.1, printed pp. 3–4). Here it is an explicit conjugation, and the
module checks directly that it matches the two normalizations.

## The argument

Write `x_w = chartEquiv c.charts x w` for the chart components of `x`. Each
has a separable characteristic polynomial, since `x` is stably conjugate to
the regular semisimple `gamma` (`charpoly_chart_of_isStablyConjugate`,
`separable_chart_of_isRegularSemisimple`).

1. **The conjugator** (`exists_conj_twistedConj_norm_eq_extendPoints`).
   `exists_conj_norm_eq_extendPoints` (in `KottwitzSplitChartCentralizer`)
   gives `h ∈ G(L)` with `h⁻¹ N(δ) h = x_L`. As in
   `exists_twistedConj_norm_eq_extendPoints`, the twisted conjugate
   `z = h⁻¹ δ φ(h)` then has norm `x_L` and commutes with `x_L`.
2. **The isomorphism of centralizers**
   (`splitCentralizerPointsEquiv`). The points of `G(L)` in the `φ`-twisted
   centralizer of `z` are exactly the `s_L` with `s ∈ G(ℚ_p)` commuting with
   `x` (`mem_twistedCentralizer_twist_iff`). The proof is the one of
   `mem_twistedCentralizer_testFrobenius_iff` over `L` itself: a point `a`
   of the twisted centralizer commutes with `x_L`, hence with `z`, since
   commutants of `x` are commutative (`commute_of_commute_basePointsMap`);
   so `φ(a) = a` and `a` comes from `G(ℚ_p)`. Conjugating by `h`
   (`mem_twistedCentralizer_twistedConj_iff`), the injective homomorphism
   `splitConj D h : s ↦ h s_L h⁻¹` maps the centralizer of `x` onto the
   twisted centralizer of `δ` (`map_twistedCentralizer_splitConj`). This
   gives the group isomorphism `splitCentralizerPointsEquiv hsplit hx hN hC`,
   with `splitCentralizerPointsEquiv … s = h s_L h⁻¹`.
3. **The tangent map** (`splitTangent D h`). On the tangent coordinates
   `(Z, t) ∈ (ℚ_p ⊗ A) × ℚ_p` it is the `ℚ_p`-linear map
   `(Z, t) ↦ (h ι(Z) h⁻¹, ι(t))` (`conjChangeCoefficients`). It sends tangent
   vectors of the centralizer of `x` to tangent vectors of the twisted
   centralizer of `δ` (`isCentralizerTangent_splitTangent`). The additive
   equation holds because conjugation by a similitude commutes with the
   involution (`involution_conj`). The twisted equation holds because
   `Z` and the unit part of `z` both commute with `x` over `L`, hence with
   each other (`commute_of_commute_changeCoefficients`), and `φ ∘ ι = ι`.
   If `s` is the Cayley point of a tangent vector `v`, then `splitConj D h s`
   is the Cayley point of `splitTangent D h v`
   (`isCayleyPoint_splitTangent`).
4. **The transport identity** (`transportTangent_splitTangent`). Let `g_x`
   and `g_δ` conjugate the geometric images of `x` and of `N(δ)` to that of
   `gamma`. For a tangent vector `v` at `x`,
   `transportTangent E_L g_δ (splitTangent D h v) = transportTangent ē g_x v`.
   With `H` the geometric image of `h`, the element `u = g_x g_δ⁻¹ H`
   commutes with the geometric image `x̄` of `x`. Over `ℚ̄_p`, commutants of
   `x̄` commute with each other (`commute_of_commute_changeCoefficients`), so
   `u` commutes with the geometric image of `Z`, and the identity follows
   from `E_L ∘ ι = ē` (`embedding_comp_baseMap`).
5. **A determinant one change of basis**
   (`exists_det_eq_one_splitTangent`). Let `b_x`, `M_x` and `b_δ`, `M_δ` be
   the tangent bases and matrices of the two normalizations. Define the
   matrix `Q` over `ℚ_p` by `splitTangent D h (b_x j) = ∑ i, Q i j • b_δ i`.
   Transporting with step 4 gives `M_x = M_δ · ē(Q)` in the coordinates of
   the transported reference basis. These coordinates are unique because
   the transported reference vectors are linearly independent over `ℚ̄_p`
   (`linearIndependent_transportTangent_one`, by flat base change of the
   `ℚ_p`-independent reference basis). Hence `det ē(Q) = 1` and `det Q = 1`.
   The matrix `P = Q⁻¹` has determinant one and
   `splitTangent D h (∑ i, P i j • b_x i) = b_δ j`.
6. **Cayley boxes** (`exists_preimage_cayleyBox_splitConj`). At all
   sufficiently high levels `m`, the preimage under the isomorphism of the
   Cayley box of `b_δ` is the Cayley box of the basis
   `j ↦ ∑ i, P i j • b_x i`. One inclusion holds at every level, by step 3.
   For the other, let `c = p^m a` be the coordinates of a point of the box of
   `b_δ`. Their coordinates `P c` in `b_x` have norm at most `C · ‖p‖^m`.
   Cayley coordinates in `b_x` form an ultrametric group chart on a ball
   of some radius `r` (`exists_isUltrametricGroupChart_cayley_base`, using
   that the centralizer subalgebra of `x` is commutative,
   `centralizer_commute_of_separable`). For `C · ‖p‖^m ≤ r` the chart gives
   a point `g` with Cayley coordinates `P c`. Uniqueness of Cayley points
   (`IsCayleyPoint.unique`) and injectivity of `splitConj` identify the
   point of the box with `g`.
7. **Measures.** By `exists_measure_cayleyBox_eq_of_det_eq_one` (in
   `KottwitzCayleyBoxVolume`), `mx` gives the Cayley boxes of `b_x` and of
   `j ↦ ∑ i, P i j • b_x i` the same volume at high levels. So for `m`
   large, `md` of the Cayley box of `b_δ` equals `mx` of its preimage, and
   both equal `V.scale · p^{-m · V.dimension}`, which is neither `0` nor
   `∞`. The isomorphism is continuous (`continuous_extendPoints`). The
   centralizer of `x` is second countable (`points_secondCountableTopology`)
   and locally compact, and the twisted centralizer of `δ` is Hausdorff and
   locally compact, both as closed subgroups
   (`isClosed_twistedCentralizer_of_continuous`, `continuous_twist`).
   `map_eq_of_measure_preimage_eq` then gives that the isomorphism carries
   `mx` to `md`.
8. **Conclusion.** Take `y = h`. The image of `md` under `g ↦ h⁻¹ g h` is
   the image of `mx` under `s ↦ h⁻¹ (h s_L h⁻¹) h = s_L`.

## Auxiliary declarations

- `mem_twistedCentralizer_id_iff`: the centralizer for the identity twist
  is the commutant. `mem_twistedCentralizer_twistedConj_iff`: conjugation by
  `h⁻¹` carries the twisted centralizer of `δ` to that of `h⁻¹ δ τ(h)`.
- `commute_of_commute_changeCoefficients`: over a commutative
  `ℚ_p`-algebra `S`, two elements of `S ⊗ A` commuting with the scalar
  extension of an element of `ℚ_p ⊗ A` whose chart components have separable
  characteristic polynomials commute with each other. Unlike
  `commute_of_commute_basePointsMap`, it concerns elements of the algebra
  rather than points, and needs no splitting hypothesis.
- `continuous_baseFieldEquiv`, `extension_isTopologicalRing`,
  `continuous_extension_baseMap`, `continuous_extension_frobenius`,
  `continuous_extendPoints`, `continuous_twist`: continuity of the maps
  between `ℚ_p`, `L` and their point groups.
- `conjChangeCoefficients f h`: the ring homomorphism
  `a ↦ h f(a) h⁻¹` from `S ⊗ A` to `T ⊗ A`, with `_apply`,
  `_algebraMap`, `_smul` and `_involution`. `involution_conj`:
  conjugation by a similitude commutes with the involution.
- `baseMap_eq_toAlgHom`, `frobenius_comp_baseMap`, `embedding_comp_baseMap`:
  `ι` is the structure map, `φ ∘ ι = ι` and `E_L ∘ ι = ē`.
- `transportTangentSemilinear e g`: `transportTangent e g` as a map
  semilinear along `e`. `transportTangent_one`: transport by the identity.
- `pointsUnitPart S`: the unit part of a point as a monoid homomorphism into
  `S ⊗ A`. `extensionGeometricPoints_extendPoints`: the geometric image of
  `s_L` is that of `s`.
- `map_eq_of_measure_preimage_eq`: let `Ψ : G ≃* H` be a continuous
  isomorphism of locally compact topological groups, `G` second countable
  and `H` Hausdorff, with Borel σ-algebras, and let `μ` and `ν` be Haar
  measures on `G` and `H`. If a set `B` with `ν B ≠ 0, ∞` has
  `ν B = μ (Ψ⁻¹ B)`, then `Ψ` carries `μ` to `ν`. The proof shows that
  `Ψ` is open (`MonoidHom.isOpenMap_of_sigmaCompact`), hence a
  homeomorphism, and compares `ν` with the image of `μ` by uniqueness of
  Haar measure (`Measure.isMulLeftInvariant_eq_smul`).
- `points_secondCountableTopology`: for `A` finite-dimensional over `ℚ`, the
  point group over a second countable topological ring is second countable.
- `isClosed_twistedCentralizer_of_continuous`: in a Hausdorff topological
  group, the twisted centralizer for a continuous twist is closed.
