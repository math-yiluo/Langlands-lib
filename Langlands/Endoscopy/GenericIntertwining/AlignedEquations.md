# Specializing the aligned wall comparisons

This is a conditional nonarchimedean reduction of the two functional
equations of AGIKMS v3, Theorem 1.8.1, on a complex line. It uses the
normalization of §1.7, pp. 24–25, the scalar Jacquet functionals of
§1.8, p. 27, and the reduction by stages of §§2.1–2.3.

## The limit on a flat section

Write \(J_z\) for the unnormalized common-Levi entry, \(r_z\) for
its normalizing factor, and \(\kappa_z\) for the correction on
translation to the Weyl target. Let \(v_z\) denote the target functional
pulled back along that translation. `Lift.JacquetLine.whittaker_of_unit`
starts from the punctured identity
\[
 b(z)c(z)v_z(J_z f)=\Omega_z(f),\qquad b(0)=1,
\]
with \(b\) analytic at zero. Assume \(c(z)a(z)\to 1\) and
\(a(z)\kappa_z r_z^{-1}=1\) on a punctured neighborhood. On the dense
open set defining the regular normalized value, the translated
unnormalized map is \(a(z)\) times the corrected normalized map.
The proof applies the identity there to a flat extension of an
arbitrary vector at zero. The finite holomorphic expansion of the
normalized map and the continued Jacquet functionals make both
evaluations continuous at zero. Uniqueness of limits on an accumulating
set gives the asserted equation. This argument allows poles and zeros
of the separate scalar factors at zero.

## Weyl operators

`ReflectedLine.ordinary_of_aligned` takes \(c\) to be the product of
inversion coefficients. `AlignedWalls.coefficient` supplies \(b\).
The signed permutation transport and the list of inversions give the
scalar limit, while the weight decomposition gives the cancellation
with the translation correction. The resulting equation is
\(\Omega_w\circ R(w)=\Omega\).

`ReflectedLine.exceptional_of_aligned` takes the Jacquet line for
\(w_0\varepsilon^{-1}\) on the inducing representation transported by
\(\varepsilon\). It pulls that line back to the original source, applies
the ordinary calculation there, and transports the target functional.
The conclusion is
\(\Omega_{w_0}\circ R(w_0)=\Omega_\varepsilon\circ L(\varepsilon)\).
The normalized operator uses the original self-lift throughout.
These are statements for supplied lifts and models. Identification of
the group, inducing data and appropriate determinant branch is required
in an application.

## Reusing both directions of the edge tests

Over `ConductorExponent.base`, `AdjacentData` assumes real direction,
centered decompositions with nonzero slopes and duality, height
pictures, meromorphic entries, injective maps into inner product
spaces and reflected adjunction on accumulating sets for outward
adjacent pairs. The composition and adjunction pattern is that of
Arthur (2013), §2.3, pp. 82–83, (2.3.8)–(2.3.10) and Proposition 2.3.1
under its induction hypotheses.

`AdjacentData.reflected` uses both directions of `AlignedWalls` for the
wall products and derives the reflected family. `ordinary` and
`exceptional` then use the forward comparisons of those same tests for
the two equations. The local comparisons, signed chambers, accumulating
factorizations, endpoint data and regularity inputs listed above remain
hypotheses. In the construction by measured rank-one cells, `IsSystem`
and (S1′) of revised §2.6 enter the Shahidi coefficient with the opposite
character on the inverse lambda constant and gamma factors. Formula
(S2′) would retain the original character on the inverse lambda
constant. The limit argument introduces no further character change.
