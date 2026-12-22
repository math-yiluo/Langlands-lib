# Euclidean chambers of the face of an inherited parabolic

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, pp. 1807–1809, expands the integral of the test against the
weight of the ambient group into terms indexed by the faces \(S'\) of the
centralizer, formula (14). Each term contains the weight \(v^{S'}_{M'}\) of
the face \(S'\) at a point of the centralizer. In the facet models of the
Library this weight is `Inherited.Parabolic.weight` of a rational parabolic
`J` (module `FacetInheritedParabolic`). It is the volume of the convex hull
of the projected vertices \(-H_P(g)\), over the chambers \(P\) of \(M\) that
lie in `J.Q`. The weight descent of the ambient weight
(`descentWeight`, module `CentralizerDescent`) is instead written with the
Euclidean function `twistedWeight` of a face of a root arrangement. This
module states the Euclidean data that identifies the two and proves the
identification.

## Notation

`Y : Inherited t S W v₀ e P` is an inherited facet model with Levi chart
`Y.M` and chambers `Y.parabolics` of `M` in `Y.C.G`. `J : Y.Parabolic T q` is
a rational parabolic with Levi roots `T`. `J.Chambers` are the chambers of
`M` whose parabolic lies in `J.Q`. `J.faceWeight g` (module
`FacetWeightSplit`) is the volume, in the relative flat `t.relative e S T`,
of the convex hull of the vertices
`Y.parabolics.vertex p g c - Y.parabolics.vertex p g 0` for
`c ∈ J.Chambers`, with `p = Y.M.project t e Y.height T`. On the other side,
`R₀ : Finset E` is a root set in a Euclidean space `E`, `a` is a Levi space
(`𝔞_M`) and `F₀` is a face of `(R₀, a)`. `faceSpace R₀ a F₀` is the space
\(\mathfrak a_{F_0}\) of the face. `GMFamily.parabolics R₀ a` are the
chambers of `a`.

## Contents

- `Inherited.Parabolic.FaceChambers J R₀ a F₀` (a structure): Euclidean
  coordinates for the chambers in `J.Q`. Its fields are
  - `chamber : J.Chambers ≃ {S : GMFamily.parabolics R₀ a // F₀ ⊆ S.val}`,
    the chambers of `M` in `J.Q` as the chambers of `(R₀, a)` containing the
    face `F₀`;
  - `coord : (rationalCharacters Y.M.G →+ ℝ) →ₗ[ℝ] a`, coordinates of the
    heights of `M` in `a`;
  - `isometry : ↥(a ⊓ (faceSpace R₀ a F₀)ᗮ) ≃ₗᵢ[ℝ] t.relative e S T`, a
    linear isometry from the relative space \(\mathfrak a_M^{F_0}\) of the
    face onto the relative flat of the chart;
  - `project`: for every height `H`, the isometry carries the orthogonal
    projection of `coord H` onto `a ⊓ (faceSpace R₀ a F₀)ᗮ` to
    `Y.M.project t e Y.height T H`.

- `Inherited.Parabolic.FaceChambers.faceWeight_eq`: let
  `X : J.FaceChambers R₀ a F₀`, `g : rationalPoints Y.C.G` and
  `H : Finset E → a`, and assume
  `H (X.chamber c) = X.coord ((Y.parabolics.chart c).height g)` for every
  `c : J.Chambers`. Then
  ```
  J.faceWeight g = projectedWeight (a ⊓ (faceSpace R₀ a F₀)ᗮ)
    (fun S : {S : GMFamily.parabolics R₀ a // F₀ ⊆ S.val} => ((-H) S.val.val : E))
  ```
  The face weight of `J` is the projected weight of the face `F₀` at the
  vertices `-H`. The right side is `leviFaceWeight R₀ a (faceSpace R₀ a F₀) (-H) F₀`
  (module `WeightProjection`) written out.

- `Inherited.Parabolic.FaceChambers.faceWeight_eq_twistedWeight`: assume
  `WeightHullStatement` (module `WeightHull`), `IsRootSet R₀`,
  `IsLeviSpace R₀ a`, `F₀ ∈ faces R₀ a`, the hypothesis on `H` above, and
  that `-H` is a positive orthogonal set for `(R₀, a)`. Then
  ```
  (J.faceWeight g : ℂ) = twistedWeight (leviRoots R₀ F₀) a (fun S => H (F₀ ∪ S))
  ```

- `Inherited.Parabolic.FaceChambers.weight_mk_eq_twistedWeight`: the same
  for the weight on the quotient by the centralizer of `z`. For
  `l : rationalPoints J.L.G`, with the hypothesis on `H` at the point
  `rationalPoints.map J.l l * g`,
  ```
  (J.weight z hz g (Quotient.mk _ l) : ℂ) =
    twistedWeight (leviRoots R₀ F₀) a (fun S => H (F₀ ∪ S))
  ```

## Proofs

**`faceWeight_eq`.** Write \(U=\mathfrak a_M\cap\mathfrak a_{F_0}^\perp\)
and \(z_S\) for the projection to \(U\) of \(-H(S)\).

1. `arthurWeight` is the volume of the convex hull of the range. The range of
   \(z\circ\) `X.chamber` is the range of \(z\), because `X.chamber` is
   surjective.
2. For a chamber `c`, the vertex `Y.parabolics.vertex p g c` is
   `p (-(H_c(g)))` (`LocalParabolics.vertex`). By the hypothesis on `H` and
   the linearity of `coord`, \(-H(\)`X.chamber c`\()\) is
   `X.coord (-(H_c(g)))`. So the field `project` gives
   `Y.parabolics.vertex p g c = X.isometry (z (X.chamber c))`.
3. `weightTransport` (module `WeightTransportProof`), applied to
   `X.isometry`, which preserves the volume measures
   (`LinearIsometryEquiv.measurePreserving`), with scale `1` and the
   translation `-vertex p g 0`, gives that the hull volume of the points
   \(-v_0+\varphi(z_{\kappa(c)})\), \(c\in\) `J.Chambers`, equals the hull
   volume of the points \(z_{\kappa(c)}\). Here \(\varphi\) is `X.isometry`,
   \(\kappa\) is `X.chamber` and \(v_0\) is `vertex p g 0`. By step 2 the
   left side is `J.faceWeight g`, and by step 1 the right side is the
   projected weight.

**`faceWeight_eq_twistedWeight`.** Rewrite with `faceWeight_eq` and apply
`faceWeight_eq_twistedWeight` of the module `CentralizerWeight`. That
theorem converts the projected weight of a face into the twisted weight of its
Levi roots, under `WeightHullStatement`.

**`weight_mk_eq_twistedWeight`.** `Inherited.Parabolic.weight_mk` (module
`FacetWeightSplit`) gives
`J.weight z hz g (Quotient.mk _ l) = J.faceWeight (rationalPoints.map J.l l * g)`.

## Use

In the expansion (14), apply this with `R₀` the roots of the centralizer and
`F₀` the face of a centralizer parabolic \(S'\), or with `R₀` the Levi roots
of a centralizer face and `F₀` a face of that Levi arrangement, as in the
terms of `descentWeight`. The structure assumes nothing about how the
centralizer roots relate to the roots of an ambient group.

## Dependencies

The last two theorems take `WeightHullStatement` as a hypothesis. This module
does not prove that statement.
