# The quasi-split `SU_3`: graded indices of the affine root groups

The module `Langlands.Geometry.Building.SU3Regression.RootGradedIndex` states the orders of the
graded pieces `U_ψ/U_{ψ+}` of the affine root groups of the quasi-split `SU_3`
(KP Lemma 3.2.5, printed p. 150), for every valuation building datum of the group. It contains
only the statement `SU3RootGradedIndexStatement` and does not prove it.

## Setting

`F` is a nonarchimedean local field of either characteristic, `q = Nat.card 𝓀[F]`, and `E/F`
is a separable quadratic extension, unramified or ramified, in every residue characteristic.
The group is `G = HermitianRoot.SchemeModel.groupScheme F E H w hw` with middle index `Unit`,
the special unitary group of the Hermitian form `hyperbolic plane ⊕ ⟨w⟩` on `E³`, as in
`Langlands.Geometry.Building.SU3Regression.RootsAndBuilding`.

`B : ValuationBuildingData G` is an arbitrary valuation building datum: a maximal split torus
`B.S` with cocharacter embedding `B.i`, and the apartment `B.Apartment` of valuations of the
root datum. No group axioms of a `KPBuildingDatum` are assumed; for a datum `D` with
`D.SatisfiesGroupAxioms` the statement applies to `D.base.toValuationBuildingData`.

The objects are the Library's, unchanged (`Langlands.Geometry.Building.KPApartment`):

- `B.affineRootGroup b ψ` is the affine root group `U_ψ = U_{b,x,ψ(x)}` of an affine
  functional `ψ` on the apartment with derivative `b` (KP Definition 6.3.1); it does not
  depend on `x` (`affineRootGroup_eq_filtration`);
- `B.apartment.affineRootGroupPlus b ψ` is `U_{ψ+} = ⋃_{c > 0} U_{ψ+c}` (KP Definition 6.3.1);
- `B.affineRoots` is the affine root system `Ψ` of KP Definition 6.3.4: the functionals `ψ`
  with derivative a relative root `b` such that `U_ψ ⊄ U_{ψ+} · U_{2b}(F)`.

## The statement

`SU3RootGradedIndexStatement`: for every `B`, every relative root `b` and every affine
functional `ψ` with `ψ.linear = rootForm B.i b`,

```text
[U_ψ : U_{ψ+}] = q ^ (e₁ + e₂),
```

where

- `e₁ = 0` if `ψ ∉ Ψ`; if `ψ ∈ Ψ`, then `e₁ = 2` when `2b` is a relative root and `E/F` is
  unramified (`IsUnramifiedLocalQuadratic F E`), and `e₁ = 1` otherwise;
- `e₂ = 1` if `2b` is a relative root and `2ψ ∈ Ψ`, and `e₂ = 0` otherwise.

The index is `Subgroup.relIndex`, which is `0` for an infinite index; the equation therefore
also asserts that `U_{ψ+}` has finite index in `U_ψ`.

The relative roots are `±a, ±2a` for a character `a`, for every such `B`. The torus `B.S` is a
maximal split torus (`B.isMaximalSplitTorus`) of the connected reductive group `G`
(`B.isConnectedReductive`). By the conjugacy of maximal split tori (`maximalSplitTorusConjugacy`,
module `Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof`), an element of `G(F)`
carries it to the diagonal torus `t ↦ diag(t, 1, t⁻¹)`. The relative roots of that torus are
`±1` and `±2` times the identity character of `𝔾ₘ`
(`HermitianRoot.SchemeModel.relativeRoots_cocharacter`, module
`Langlands.GroupScheme.Examples.HermitianRootUnitRelativeRoots`), and
`relativeRoots_image_of_transport` carries them back to `B.i`. The proof of
`su3AffineRoots_of_base` (module `Langlands.Geometry.Building.SU3Regression.AffineRootsProof`)
carries out this argument. So `2b` is a relative root exactly for `b = ±a`, and for `b = ±2a`
the formula reads `q` or `1` according as `ψ ∈ Ψ` or not.

## Origin of the formula

### KP's valuation is a point of every apartment

KP compute with one valuation of the root datum, (3.2.3) and (3.2.7). In the coordinates
`u_a(u, v)` of `U_a(F)` (`u, v ∈ E` with `u ū = v + v̄`), where `U_{2a}(F)` consists of the
`u_a(0, v)`, it is

```text
φ_a(u_a(u, v)) = (ω(v) − μ)/2,    φ_{2a}(u_a(0, v)) = ω(v) − μ,
```

and the same with `+μ` for `−a` and `−2a`. Here `ω` is the valuation of `E` extending the
normalized valuation of `F`, and `μ = sup{ω(x) | x ∈ E, x + x̄ = 1}` (KP (2.8.1)). Its
filtrations `U_a(F)_r = {φ_a ≥ r}` and `U_{2a}(F)_r = {φ_{2a} ≥ r}` are KP's shifted filtrations
(3.2.2) and (3.2.1).

The apartment of every datum `B` contains this valuation. The proof of `su3AffineRoots_of_base`
takes algebraic `SU₃` coordinates `C` of `U_{±a}` and `U_{±2a}` whose antidiagonal Weyl element
normalizes the torus (`algebraicSU3RootCoordinatesExistence`, module
`Langlands.Geometry.Building.AlgebraicSU3RootCoordinatesExistenceProof`). They have the equation
`v + v̄ = u ū` and the group law of KP's group `U_{E/F}` of (2.7.2) (`SU3Root.Parameters`), with
their field extension `C.base ⊂ C.extension` in place of `F ⊂ E`. That proof also takes the
valuation `ω = FieldTheory.henselianSeparableAddValuation` of `C.extension`, the extension of the
normalized valuation of `F`. It is invariant under conjugation and norm-calibrated
(`IntegerValuation.IsNormCalibrated`: `ω` is the order of the norm divided by the degree). The
proof shows that `ω` is integer-valued when `E/F` is unramified and is a ramified quadratic
valuation when `E/F` is ramified.

The residue counts below need more: the coordinate tower `C.base ⊂ C.extension` is `F ⊂ E`, not
merely a quadratic extension whose valuation has the same values. An unramified enlargement of
the base would keep those values and change the residue fields. The proof of
`algebraicSU3RootCoordinatesExistence` builds its coordinates with
`SimpleRootFiber.fiberSU3Coordinates`, through
`exists_algebraicSU3RootCoordinates_of_product_of_adjacent` (module
`Langlands.Geometry.Building.AlgebraicSU3RootCoordinatesConstruction`). Take `C` to be these
coordinates. The lemmas cited in this section hold for every choice of coordinates. The
construction works in a finite Galois extension `K/F` that splits the centralizer `Z` of `B.S`.
It sets `C.extension := fiberField`, the fixed field of the Galois stabilizer of an absolute root
`β₀` restricting to `a` (`SimpleRootFiber.fiberField`, module
`Langlands.GroupScheme.Rational.SimpleRootFiberPinning`). It sets `C.base := pairField`, the
fixed field of the stabilizer of the absolute root `β₀ + β₀'` (`SimpleRootFiber.pairField`,
module `Langlands.GroupScheme.Rational.SimpleRootFiberPartners`). Here `β₀'` is the partner of
`β₀`, the other absolute root restricting to `a`, and `β₀ + β₀'` restricts to `2a`. The element
`g ∈ G(F)` that carries `B.S` to the diagonal torus `S` carries `Z` to the centralizer `T` of
`S`, the diagonal maximal torus. It carries the absolute roots of `Z` to those of `T`. Since `g`
is rational, this correspondence is compatible with the Galois action and with restriction to
the split tori. For `T`, KP §2.7 (printed pp. 108–109) uses the diagonal entries as
coordinates: the character lattice is `X^*(T) = ℤ³/ℤ(1, 1, 1)` and the cocharacter lattice is
`X_*(T) = ℤ³₀`, the triples with sum zero. The Galois group acts on both through `Gal(E/F)`.
On `X^*(T)` its nontrivial element acts by `[(x, y, z)] ↦ [(−z, −y, −x)]`, and restriction to
`S` is `[(x, y, z)] ↦ x − z`. The absolute roots restricting to the positive root `1` of `S` are
the classes `ã = [(1, −1, 0)]` and `ã′ = [(0, 1, −1)]`, which this element exchanges. Their sum
`b̃ = [(1, 0, −1)]` restricts to `2` and is fixed. The roots restricting to the negative root are
`−ã` and `−ã′`, with sum `−b̃`. Hence `K` contains a copy of `E`, the stabilizer of `β₀` is `Gal(K/E)`, and the
stabilizer of `β₀ + β₀'` is `Gal(K/F)`. So `C.extension` is that copy of `E` and `C.base` is
`F`, and the tower `C.base ⊂ C.extension` is `F ⊂ E` up to an `F`-isomorphism. This isomorphism
carries the
involution `SU3Root.fieldInvolution C.base C.extension` to the conjugation of `E/F`. It also
carries `ω` to KP's `ω`, since both extend the normalized valuation of `F` and `F` is complete.
The valuation rings, the filtrations `E_r` and the residue fields correspond. In particular
the residue field of `C.extension` is `𝔣_E`, with `q²` elements if `E/F` is unramified and `q`
if it is ramified, and the residue field of `C.base` is `𝔣`, with `q` elements.

The Library proves `AlgebraicSU3RootCoordinates.coordinateOrigin_depths` and
`coordinateOrigin_double_depths` (module `Langlands.Geometry.Building.ValuedSU3CoordinateAssembly`).
They apply to the apartment of `B` with the order of `F` normalized
(`KPApartmentData.reindexOrder`); their compatibility hypothesis comes from
`B.isOmegaCompatible`. By them the apartment has a point `x₀ = C.coordinateOrigin` with the
following values. On `U_{±a}` the value at coordinates `p = (u, v)` is
`SU3Root.Parameters.depthA ω p = ω(v)/2`. On `U_{±2a}` it is
`SU3Root.Parameters.depthDouble ω = ω(v)`. Translating a point by `t` adds `b(t)` to the
valuation of the root `b`: `U_{b,t+x,r} = U_{b,x,r−b(t)}` (`KPApartmentData.filtration_vadd`,
KP Lemma 6.1.6). Take `t` with `a(t) = −μ/2`. Then the point `x_KP = t + x₀` has the values
`(ω(v) − μ)/2` on `U_a`, `ω(v) − μ` on `U_{2a}`, `(ω(v) + μ)/2` on `U_{−a}` and `ω(v) + μ` on
`U_{−2a}`. These are KP's (3.2.3) and (3.2.7).

The groups `U_ψ` and `U_{ψ+}` and the set `Ψ` do not depend on the point used to compute them
(KP Definition 6.3.1, `affineRootGroup_eq_filtration`, `mem_affineRootGroupPlus_iff`). Moving
the point from `x₀` to `x_KP` changes `r = ψ(x)` by `ψ.linear t = b(t)`, the same amount as the
valuation of the root `b`, so `U_ψ`, `U_{ψ+}` and the index are unchanged. In the coordinates
`C`, with `C.base ⊂ C.extension` identified with `F ⊂ E` and their valuation with `ω` as above,
the valuation at `x_KP` is KP's valuation. KP's computation therefore computes `[U_ψ : U_{ψ+}]`
for every datum, at `r = ψ(x_KP)`. No hypothesis on the datum or on the residue characteristic
is needed.

### The exact sequence

Let `b = a` be the non-divisible positive root; for `b = −a` the computation is the same with
the opposite shift (3.2.7). Put `r = ψ(x_KP)`. Then `U_ψ = U_a(F)_r` and `U_{ψ+} = U_a(F)_{r+}`.
By KP Remark 6.3.2 (Axiom V4), `U_{2ψ} = U_ψ ∩ U_{2a}(F) = U_{2a}(F)_{2r}`. So the exact sequence
`1 → U_{2a}(F) → U_a(F) → U_a(F)/U_{2a}(F) → 1` gives, as in the proof of Lemma 3.2.5 (printed
p. 151),

```text
1 → U_{2a}(F)_{2r}/U_{2a}(F)_{2r+} → U_a(F)_r/U_a(F)_{r+}
  → [U_a(F)/U_{2a}(F)]_r/[U_a(F)/U_{2a}(F)]_{r+} → 1,
```

where `[U_a(F)/U_{2a}(F)]_r` is the image of `U_ψ` and `[U_a(F)/U_{2a}(F)]_{r+}` that of
`U_{ψ+}`. Hence `[U_ψ : U_{ψ+}]` is the product of the orders of the two outer terms.

- The first term is the graded piece `U_{2ψ}/U_{2ψ+}` of the root `2a`. Since `4a` is not a
  root, Definition 6.3.4 says it is nontrivial exactly when `2ψ ∈ Ψ`. Then it is a
  one-dimensional `𝔣`-vector space, isomorphic to the trace-zero line `𝔣_E⁰` of `𝔣_E` if
  `E/F` is unramified and to `𝔣_E = 𝔣` if `E/F` is ramified (Lemma 3.2.5(1) and its proof).
  In both cases it has `q` elements.
- The third term is the graded piece of the image of `U_ψ` in `U_a(F)/U_{2a}(F)`. By
  Definition 6.3.4, in the form of Remark 6.3.5, it is nontrivial exactly when `ψ ∈ Ψ`, so it
  is trivial when `ψ ∉ Ψ`. To compute it, work in the shifted normalization (3.2.2), that is,
  at `x_KP`. The isomorphism `U_a(F)/U_{2a}(F) → E`, `u_a(u, v) ↦ u`, of KP Fact 2.7.1 carries
  the image filtration to the valuation filtration `E_r = {u ∈ E | ω(u) ≥ r}` (Lemma 3.2.2,
  whose proof uses the shift by `μ`). So the third term is `E_r/E_{r+}`. This quotient is
  nontrivial exactly when `r` is a value of `ω` on `E^×`, that is, when `r ∈ J_{a/2a}`. Here
  `J_{a/2a}` is `ℤ` if `E/F` is unramified and `½ℤ` if `E/F` is ramified (Corollary 3.2.4).
  When `ψ ∈ Ψ`, multiplication by a power of a uniformizer of `E` identifies `E_r/E_{r+}` with
  `𝔣_E` (proof of Lemma 3.2.5). The third term then has `q²` elements if `E/F` is unramified
  and `q` elements if `E/F` is ramified.

Multiplying the orders gives `q^(e₁+e₂)`. Lemma 3.2.5(2)–(4) are the three cases with a
nontrivial graded piece. In (2), `r ∈ ½J_{2a}` and `r ∉ J_{a/2a}`, so only the first term is
nontrivial (order `q`). An example is `r = ½` when `E/F` is unramified. In (3) only the third
term is nontrivial, and `E/F` is ramified (order `q`). In (4) both are, `E/F` is unramified,
and the graded piece is `U_{𝔣_E/𝔣}(𝔣)`, of order `q³`. For `b = 2a`, Definition 6.3.4 makes
`ψ ∈ Ψ` equivalent to `U_ψ ≠ U_{ψ+}`, and Lemma 3.2.5(1) gives the order `q`.

Here `Ψ` is defined by Definition 6.3.4 and the index by `Subgroup.relIndex`. The jump sets of
Corollary 3.2.4 enter only the explanation above, not the statement, and the statement does not
use KP's Remark 3.2.3. The authors' corrections (version of 1 November 2024, p. 26) replace
that remark by the revised §1.6.

### Vertices

For every datum `B`, `su3AffineRoots_of_base` describes the affine roots by a base point
`x₀` (KP Corollary 3.2.6). The orders above then become the ones KP use for the reduced building
and the depth-zero quotients (KP §3.2(c)). Take an affine functional `ψ` with derivative `±a`
vanishing at a point `x`, and put `t = a(x − x₀)`, so that `ψ(x₀) = ∓t`.

- If `E/F` is unramified and `x₀` is an unramified base point (`B.IsUnramifiedSU3BasePoint`),
  the affine roots are the `ψ` with `ψ(x₀) ∈ ℤ`. The special points of KP §3.2(c) are the `x`
  with `t ∈ J_a = ½ℤ`. At those with `t ∈ ℤ` the index is `q³` (`ψ, 2ψ ∈ Ψ`,
  Lemma 3.2.5(4)). At those with `t ∈ ½ + ℤ` it is `q` (`2ψ ∈ Ψ`, `ψ ∉ Ψ`, Lemma 3.2.5(2)).
- If `E/F` is ramified and `x₀` is a ramified base point (`B.IsRamifiedSU3BasePoint a x₀`), the
  affine roots with derivative `±a` are those with `ψ(x₀) ∈ ½ℤ`. Those with derivative `±2a`
  are those with `ψ(x₀) ∈ ½ + ℤ`. The special points are the `x` with `t ∈ J_a = ¼ℤ`. There
  `ψ ∈ Ψ` means `t ∈ ½ℤ` and `2ψ ∈ Ψ` means `t ∈ ¼ + ½ℤ`. Exactly one of these holds, and the
  index is `q` at every special point (Lemma 3.2.5(2),(3)).

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University
  Press, 2023 (`kaletha-prasad-2023-bruhat-tits-new-approach`): §2.7, the absolute and relative roots
  of the diagonal torus and their Galois action (printed pp. 108–109); (2.7.2) and Fact 2.7.1
  (printed p. 110); (2.8.1) and Lemma 2.8.1 (printed p. 111); §3.2(b), (3.2.1)–(3.2.7),
  Lemma 3.2.2, Corollary 3.2.4 and Lemma 3.2.5 with its proof (printed pp. 148–151); §3.2(c)
  and Corollary 3.2.6 (printed pp. 152–153); Lemma 6.1.6 (printed p. 200); Definition 6.3.1,
  Remark 6.3.2, Definition 6.3.4 and Remark 6.3.5 (printed pp. 217–218).
- Tasho Kaletha and Gopal Prasad, *Corrections and additions in the book "Bruhat–Tits theory:
  a new approach"*, version of 1 November 2024 (`kaletha-prasad-2024-corrections`): the
  Chapter 3 entry on Remark 3.2.3 (p. 26).
