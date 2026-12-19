# Iwasawa heights of a Levi component and of its simply connected cover

In *À propos du lemme fondamental pondéré tordu* (Math. Ann. 343, 2009),
§4.3, p. 147, Waldspurger replaces a connected reductive group \(L\) by its
simply connected cover \(\pi : L_{sc}\to L\). For \(l\in L_{sc}(F)\) he
uses the equality of weights
\[
  v^L_R(\pi(l)) = v^{L_{sc}}_{R_{sc}}(l).
\]
The module `Langlands.Endoscopy.Weighted.SimplyConnectedTransport` proves
the Euclidean form of this equality, `IsCoverComparison.twistedWeight_eq'`.
That theorem assumes the compatibility `hheight` between the two families
of heights. This module states the group data under which the Iwasawa
heights of `Langlands.Endoscopy.Weighted.TwistedHeight` satisfy `hheight`,
and derives the equality of weights for those heights.

## The data `CoverHeightData`

The structure `CoverHeightData HL Bs Us MS Rs as` has the following
parameters.

- `HL : TwistedHeightData B U M R a` gives the heights of \(L(F)\). Here
  \(L(F)\) is the group of rational points of the group scheme `G`, with
  root set `R`, Levi space `a` and Levi `M`.
- `Bs`, `Us` are the twisted space and unit for the rational points of a
  group scheme `S`, which plays the role of \(L_{sc}\). `MS` is the Levi
  of the cover, `Rs` its root set and `as` its Levi space, in a Euclidean
  space `E'`.

Its fields are:

- `sc : TwistedHeightData Bs Us MS Rs as`: the heights of the cover.
- `iso : E' →ₗᵢ[ℝ] E` with `comparison : IsCoverComparison iso Rs as R a`.
  The range of `iso` is the orthogonal complement of `centralSpace R`, it
  carries `Rs` onto `R`, and `as` is the inverse image of `a`.
- `π : S ⟶ G` and `πM : MS ⟶ M`: the cover and its restriction to the Levi
  components. On rational points, `embed` says that `π` composed with the
  embedding of the Levi of the cover equals the embedding of `M` composed
  with `πM`.
- `level`: `π` maps the hyperspecial subgroup `Us.K` into `U.K`.
- `unipotent`: for a regular point `x` of `as`, `π` maps the unipotent
  group `sc.N (posSet Rs x)` of the chamber of `x` into the unipotent group
  `HL.N (posSet R (iso x))` of the chamber of `iso x`.
- `project`: for every \(h : X^*(M_{sc}) \to \mathbb R\), `iso` maps
  `sc.project h` to `HL.project (h ∘ πM^*)`. Here `πM^*` is
  `characterRestrict πM`, the restriction of rational characters of `M` to
  `MS`. So `iso` is the map
  \(\mathfrak a_{M_{sc}}\to\mathfrak a_M\) induced by `πM`.

For the actual cover these hold for a hyperspecial subgroup of
\(L_{sc}(F)\) that maps into the one of \(L(F)\): the cover maps Levi
subgroups to Levi subgroups and restricts to an isomorphism on unipotent
radicals of corresponding parabolic subgroups. The Library has no
group-scheme construction of the simply connected cover, so this module
does not construct `CoverHeightData`; the cover enters only through these
fields.

## Results

Throughout, `C : CoverHeightData HL Bs Us MS Rs as`.

- `localHeight_characterRestrict` (before the structure): local heights
  are natural. For `f : H ⟶ M`, `h` in `H(F)` and a rational character
  \(\chi\) of `M`, the height of `h` evaluated on the restriction of
  \(\chi\) equals the height of `f(h)` evaluated on \(\chi\). Both sides
  have exponential \(|\chi(f(h))|\) (`exp_localHeight`,
  `rationalCharacterEval_characterRestrict`), and the exponential is
  injective.
- `leviHeight_map`: for `m` in `MS(F)`,
  `iso (C.sc.leviHeight m) = HL.leviHeight (πM m)`. This follows from
  `project` and `localHeight_characterRestrict`.
- `height_map`: let `a` be a Levi space for `R` and `x` a regular point of
  `as`. For `l` in `S(F)`,
  `iso (C.sc.height l (posSet Rs x)) = HL.height (π l) (posSet R (iso x))`.
  Write \(l = u\,m\,k\) in the Iwasawa decomposition of the cover for the
  chamber of `x`. Applying `π` gives an Iwasawa decomposition of
  \(\pi(l)\) for the chamber of `iso x`, by `embed`, `unipotent` and
  `level`. The height does not depend on the decomposition
  (`TwistedHeightData.height_eq`), so it is the Levi height of
  \(\pi_M(m)\). Then `leviHeight_map` applies. The chamber of `iso x` is a
  parabolic of `R` and `a` by `IsCoverComparison.isRegular_map`.
- `height_map_starProjection`: the same identity with the orthogonal
  projection to the complement of `centralSpace R` applied to the right
  side. That projection fixes the range of `iso`. This is the hypothesis
  `hheight` of `IsCoverComparison.projectedWeight_eq` and of
  `IsCoverComparison.twistedWeight_eq'`.
- `twistedWeight_map`: assume `WeightHullStatement` (hypothesis `hW`). Let
  `R` be a root set with Levi space `a`, and `l` in `S(F)` such that the
  negative heights `-HL.height (π l)` form a positive orthogonal set for `R`
  and `a`. Then
  `twistedWeight R a (HL.height (π l)) = twistedWeight Rs as (C.sc.height l)`,
  that is, \(v^L_R(\pi(l)) = v^{L_{sc}}_{R_{sc}}(l)\). It applies
  `IsCoverComparison.twistedWeight_eq'` with `height_map_starProjection`.

## Scope

- `twistedWeight_map` depends on `WeightHullStatement`, which it takes as a
  hypothesis; this file does not prove it.
- Positivity of the negative heights of \(\pi(l)\) is a hypothesis.
- The file does not construct the simply connected cover or a term of
  `CoverHeightData`.
