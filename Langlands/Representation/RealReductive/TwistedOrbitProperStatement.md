# Properness of twisted conjugation over compact sets of `θ`-regular points of `U(n)`

Module `Langlands.Representation.RealReductive.TwistedOrbitProperStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`TwistedOrbitProperStatement n`, and does not prove it. It is the item S11.1′ of the design
note `notes/representation/real-reductive-groups-design.md` (WP11), one of the geometric
inputs of steps (2) and (3) of the computation of the twisted orbital integrals of Lefschetz
functions (S11.1). It uses the vocabulary of the module
`Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs` (namespace
`Langlands.Shimura.ClozelRealPlace`): `MatrixAlgebra n = Unit → M_n(ℂ)`,
`ComplexGroup n = GL_n(ℂ)`, `compactInvolution n` (whose unitary group is `U(n)`) and
`IsRegular` (separable characteristic polynomial, that is, regular semisimple); `twistedClass`
comes from `Langlands.TraceFormula` and `σ.twistedNorm` from
`Langlands.Shimura.Unitary.UnitaryTwistedNorm`.

## Statement

- **The involution.** As in `TwistedConjugacyInKStatement`: `σ(X) = J X* J` with `J`
  Hermitian (hence `J² = 1`), `θ(g) = σ(g)⁻¹` (`σ.inverseUnits`), which preserves `U(n)`, and
  the norm `N t = t θ(t)` (`σ.twistedNorm t`).
- **Hypotheses.** `C ⊆ GL_n(ℂ)` is compact, contained in `U(n)`, and `N t` is regular
  semisimple for every `t ∈ C`. For instance, `C` can be a compact subset of the regular part
  of a twisted torus `T δ₀`, where `δ₀ ∈ U(n)` has regular norm and `T` is its twisted
  centralizer.
- **(a) Properness.** For every compact `Q ⊆ GL_n(ℂ)`, the set of pairs
  `(x, t) ∈ GL_n(ℂ) × GL_n(ℂ)` with `t ∈ C` and `x⁻¹ t θ(x) ∈ Q` is compact: the map
  `(x, t) ↦ x⁻¹ t θ(x)` is proper on `GL_n(ℂ) × C`.
- **(b) Closedness.** The union over `t ∈ C` of the twisted classes
  `twistedClass ⊤ σ.inverseUnits t = {x⁻¹ t θ(x) | x ∈ GL_n(ℂ)}` is closed in `GL_n(ℂ)`.

Two consequences are used but not stated in the module. The twisted centralizer of every
`t ∈ C` is compact, since it is a closed subset of the compact fibre of (a) over `t`. If
`C ⊆ T δ₀` with `T` compact, the map is proper on `T \ GL_n(ℂ) × C`. Hence, by dominated
convergence on `T \ GL_n(ℂ)`, `t ↦ O_{tθ}(φ)` is continuous on the regular part of `T δ₀`
for every continuous compactly supported `φ`. Here the twisted centralizer of every regular
`t ∈ T δ₀` is `T`.

## Sources

For `θ = 1` the statement is Harish-Chandra's compactness lemma at a compact Cartan subgroup.
Clozel–Labesse 1999 (Appendice A of Labesse, *Cohomologie, stabilisation et changement de
base*, Astérisque 257), proof of Théorème A.1.1, printed p. 121, uses the closedness of
twisted orbits in the twisted case without proof. No available source prints the twisted
case. The route below is derived.

## Route

Write `x = k exp(X)` with `k ∈ U(n)` and `X ∈ 𝔭`, the Hermitian matrices. Then
`x⁻¹ t θ(x) = t' exp(−Ad(t'⁻¹) X) exp(dθ X)` with `t' = k⁻¹ t θ(k)`, a point of the compact
set `U(n) · C` of twisted `U(n)`-conjugates of points of `C`; every such `t'` again has
regular norm, since `N t'` is conjugate to `N t`. The map `X ↦ Ad(t'⁻¹) X − dθ X` is
injective on `𝔭`: its kernel is the fixed space in `𝔭` of `Ad(t' ⋊ θ)`, which is
`X ↦ −u X u⁻¹` on `𝔭` with `u = t' J` (as `dθ X = −J X J` there). If `X = −u X u⁻¹`, then `X`
commutes with `u² = t' J t' J = N t'`, which is regular semisimple, so `X` and `u` both lie in
the commutative algebra `ℂ[u²]`, and `X = −X = 0`. By continuity in `t'`, the map has a lower
bound `c |X|` uniform on the compact set `U(n) · C`. In the symmetric space `GL_n(ℂ)/U(n)`, which has non-positive
curvature, `d(exp(Y) o, exp(Z) o) ≥ |Y − Z|`. So the `𝔭`-component of `x⁻¹ t θ(x)` has length
at least `c |X|`, and `X` stays bounded when `x⁻¹ t θ(x) ∈ Q`, which gives (a). (b) follows
from (a), since the image of the closed set `GL_n(ℂ) × C` under a proper continuous map into
a locally compact Hausdorff space is closed.

## Use

`TwistedWeylIntegrationStatement` and the continuity of the twisted orbital integrals on the
regular part of a compact twisted torus (S11.1, step (3)) rest on (a) and (b).
