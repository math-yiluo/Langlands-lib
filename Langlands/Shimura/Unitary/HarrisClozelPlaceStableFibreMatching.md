# Stable matching on a regular twisted norm fibre at a place

The module `Langlands.Shimura.Unitary.HarrisClozelPlaceStableFibreMatching` works at one place
`v` of `ℚ` and fixes a regular unitary unit `a` of the division algebra `A`. It defines the local
fibre of the twisted norm over `1 ⊗ a` and the set of points of the unitary group whose image is
conjugate to `1 ⊗ a`. It proves that all points of the fibre have the same twisted centralizer.
It then defines the predicate `IsPlaceStableFibreMatching`. The predicate says that a local function
`φ` on the division group and a local function `f` on the unitary group satisfy the following
identity: the sum of the twisted orbital integrals of `φ` over the twisted classes of the fibre
equals the sum of the orbital integrals of `f` over the conjugacy classes of that set. All
representatives use one centralizer measure.

## Setting

- `D : CentralSimpleUnitaryData E F A n`: `E` is totally real, `F/E` is a totally complex quadratic
  extension, and `A` is a central division algebra over `F` with the involution `D.involution` of
  the second kind. `a ∈ D.involution.unitary` is a unit of `A` with `σ(a) a = 1`, and
  `JacquetLanglands.IsRegular F A a` says that `a` is regular.
- `G_ℚ = divisionRationalGroup D` (module `HarrisClozelDivisionRationalPlaces`) is the group
  scheme over `ℚ` whose points in a commutative `ℚ`-algebra `R` are the units of `R ⊗_ℚ A`.
  `G₀ = D.rationalUnitaryGroupScheme` is the unitary group of `D` over `ℚ`. The map
  `affinePointsTarget (unitaryDivisionInclusion D)` sends its points into `G_ℚ`.
- At a place `v` of `ℚ`, `θ_v = divisionRationalLocalTwist D v` is the twist of `G_ℚ(ℚ_v)` that is
  `x ↦ σ(x)⁻¹` in the coordinates `ℚ_v ⊗_ℚ A`. The point
  `divisionRationalLocalPoint D v a ∈ G_ℚ(ℚ_v)` (module `HarrisClozelDivisionRationalGoodPlaces`)
  has coordinates `1 ⊗ a`.
- `ConjugacyRepresentatives twist X` (module `KottwitzStableOrbitalMatching`) is a finite family
  `rep : Fin count → X`. Every point of `X` is `twist`-conjugate in the whole group to some
  `rep i`, and distinct indices give points that are not `twist`-conjugate. For the twist
  `MonoidHom.id` this is ordinary conjugacy. The integral `twistedOrbitalIntegral (MonoidHom.id _)`
  is the ordinary orbital integral, and `twistedCentralizer (MonoidHom.id _) y` is the centralizer
  of `y`.
- `placeFibreCentralizerEquiv D ha hreg v hy hy'` (module `HarrisClozelPlaceFibreCentralizers`)
  applies when `y θ_v(y) = 1 ⊗ a` and the image of `y' ∈ G₀(ℚ_v)` is `g⁻¹ (1 ⊗ a) g`. It is the
  isomorphism of topological groups, given by conjugation by `g`, from the twisted centralizer of
  `y` in `G_ℚ(ℚ_v)` to the centralizer of `y'` in `G₀(ℚ_v)`.
- `transportOrbitSubgroupMeasure h m` (module `HarrisClozelSignOrbitalAverage`) carries a measure
  `m` on a subgroup `H` to a subgroup `H'` along an equality `h : H' = H`.

## Definitions

- `placeTwistedFibre D a v = {y ∈ G_ℚ(ℚ_v) | y θ_v(y) = 1 ⊗ a}`.
- `placeUnitaryStableSet D a v` is the set of `y' ∈ G₀(ℚ_v)` whose image in `G_ℚ(ℚ_v)` equals
  `g⁻¹ (1 ⊗ a) g` for some `g ∈ G_ℚ(ℚ_v)`.
- The local instance `instIsMulRightInvariantTransportOrbitSubgroupMeasure` records that
  `transportOrbitSubgroupMeasure h m` is right invariant when `m` is. It restates the Library
  theorem `transportOrbitSubgroupMeasure_isMulRightInvariant` (module
  `HarrisClozelFibreConjugation`) as an instance, so that the compatibility conditions below can
  be stated.
- `IsPlaceStableFibreMatching D ha hreg v hy₀ rD rU gU hgU mG mG' φ f` takes the following data:
  - `hy₀ : y₀ ∈ placeTwistedFibre D a v`;
  - `rD : ConjugacyRepresentatives θ_v (placeTwistedFibre D a v)`;
  - `rU : ConjugacyRepresentatives (MonoidHom.id _) (placeUnitaryStableSet D a v)`;
  - `gU : Fin rU.count → G_ℚ(ℚ_v)` with
    `hgU l : image of rU.rep l = (gU l)⁻¹ (1 ⊗ a) (gU l)`;
  - measures `mG` on `G_ℚ(ℚ_v)` and `mG'` on `G₀(ℚ_v)`;
  - functions `φ : G_ℚ(ℚ_v) → ℂ` and `f : G₀(ℚ_v) → ℂ`.

  The predicate holds when the following is true. Let `mC` be any right-invariant Haar measure on
  the twisted centralizer `C` of `y₀`. Let `ν j` be measures on the quotients by the twisted
  centralizers of `rD.rep j`, each compatible (`IsCompatible`) with `mG` and with `mC` carried to
  that twisted centralizer (which equals `C`). Let `ν' l` be measures on the quotients by the
  centralizers of `rU.rep l`, each compatible with `mG'` and with the image of `mC` under
  `placeFibreCentralizerEquiv D ha hreg v hy₀ (hgU l)`. Then

  `∑ j, TO_{θ_v}(rD.rep j, ν j, φ) = ∑ l, O(rU.rep l, ν' l, f)`.

## Results

- `twistedCentralizer_divisionRationalLocalTwist_eq D ha hreg v hy hy₀`: for `a` unitary and
  regular, if `y` and `y₀` both lie in `placeTwistedFibre D a v`, then
  `twistedCentralizer θ_v y = twistedCentralizer θ_v y₀`.

## Proofs

The theorem is proved by extensionality. By
`mem_twistedCentralizer_divisionRationalLocalTwist_iff` (module
`HarrisClozelPlaceFibreCentralizers`), for each fibre point a point `c` of `G_ℚ(ℚ_v)` lies in its
twisted centralizer exactly when `θ_v(c) = c` and `c` commutes with `1 ⊗ a`. This condition does
not depend on the fibre point. The definitions have no proof content.

## Scope

- The predicate is stated only at norms `1 ⊗ a` of rational regular unitary units `a`. These are
  the points that occur in the global comparison. It does not cover arbitrary regular elements of
  `G₀(ℚ_v)`, and it does not include the vanishing conditions for points that are not norms.
- The predicate is a definition. The module proves no instance of it. Whether `φ` and `f` satisfy
  it at a given place must be proved elsewhere or assumed.
- The predicate quantifies over all right-invariant Haar measures `mC` and over all compatible
  quotient measures. Existence of compatible quotient measures is not asserted.
- No signs occur. On the unitary side the classes are the conjugacy classes of `G₀(ℚ_v)` in the
  set `placeUnitaryStableSet D a v`. One measure is carried to each centralizer through
  `placeFibreCentralizerEquiv`, and each sum term has coefficient one.

## Origin

Clozel (1991, §4.3, (4.14), printed p. 125) defines the stable twisted orbital integral of `φ` at
a stable class `γ` of the unitary group as the sum of the twisted orbital integrals over the
twisted classes of points `η` with norm `γ`. Clozel (1991, §4.4, (4.15)(i), printed p. 125) calls
local functions `φ_v` and `f_v` associated if, for every regular `γ` of the unitary group at `v`,
the stable orbital integral of `f_v` at `γ` vanishes when `γ` is not a norm and equals the stable
twisted orbital integral of `φ_v` when `γ = N δ`. Condition (4.15)(ii) adds the vanishing of
the stable twisted orbital integral at a `θ`-regular `δ` whose norm class has no representative
in the unitary group; a single such norm can have several twisted conjugacy classes.

`IsPlaceStableFibreMatching` is modelled on the equality in (4.15)(i) at the norm `1 ⊗ a` of a
rational regular unitary unit. Since `θ_v` is an involution, a twisted conjugate `g⁻¹ y θ_v(g)` of
a fibre point `y` has norm `g⁻¹ (1 ⊗ a) g`. So the twisted classes of points `η` with `η θ_v(η)`
conjugate to `1 ⊗ a` in `G_ℚ(ℚ_v)` are exactly the twisted classes that meet the fibre
`placeTwistedFibre D a v`, and the left sum runs over these. The right sum runs over the
conjugacy classes of `G₀(ℚ_v)` in `placeUnitaryStableSet D a v`.

The predicate matches Clozel's stable sums only through two identifications. First, Clozel's
norm condition must agree with conjugacy of `η θ_v(η)` to `1 ⊗ a` in `G_ℚ(ℚ_v)`. Second,
Clozel's stable class of `1 ⊗ a` in the unitary group must agree with
`placeUnitaryStableSet D a v`. Both rest on a fact about regular semisimple elements of these
inner forms of general linear groups: they are stably conjugate exactly when they are conjugate
in `G_ℚ(ℚ_v)`. The module does not prove either identification. The centralizer measures are
matched by the local centralizer correspondence of the Library. The same-centralizer theorem uses
only Library results.
