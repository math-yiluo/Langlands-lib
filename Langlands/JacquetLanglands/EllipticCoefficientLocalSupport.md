# Local support of supercuspidal coefficients along regular elliptic conjugacy orbits

This module defines the functions on the central quotient that appear as
integrands in elliptic orbital integrals of inverse matrix coefficients. It
proves their common compact support and local constancy near a regular
elliptic element of `GL_n(F)`. All declarations are in the namespace
`Langlands.JacquetLanglands.EllipticCoefficient`.

## Conjugation on the central quotient

For a group `G` and `q ∈ G/Z(G)`, `conjugate q g` is `x⁻¹gx` for any
representative `x` of `q`. This is well defined because conjugation by a
central element is trivial. `conjugate_mk` records the value at the class of
`x`. For a topological group three maps are continuous:

- `continuous_conjugate`: the map `(g, q) ↦ conjugate q g`, jointly;
- `continuous_conjugate_inv`: the map `(g, q) ↦ conjugate q g⁻¹`, jointly;
- `continuous_conjugate_at g`: the map `q ↦ conjugate q g`.

The quotient map `G → G/Z(G)` is an open quotient map, and so is its product
with the identity. Each continuity statement therefore reduces to the
continuity of `(g, x) ↦ x⁻¹gx` on `G × G`.

## Orbit coefficients

Let `π` be a representation of `G = GL_n(F)` on a complex vector space, `v`
a vector and `ℓ` a smooth functional. Then `orbitCoefficient π v ℓ g` is the
function `q ↦ ℓ(π(conjugate q g)⁻¹ v)` on `G/Z`. It is the inverse
coefficient `h ↦ ℓ(π(h⁻¹)v)` along the conjugacy class of `g`.

`exists_open_eq_orbitCoefficient` assumes that `F` has characteristic zero,
`n > 0`, `π` is supercuspidal (`GeneralLinear.IsSupercuspidal`) and `γ` is
regular elliptic. It gives an open `U ∋ γ` and a compact `C ⊆ G/Z`. For every
`g ∈ U`, `orbitCoefficient π v ℓ g` is supported in `C` and equals
`orbitCoefficient π v ℓ γ`.

Let `W` be the set of regular elliptic elements with the same determinant
order (`SupercuspidalCutoff.detOrd`) as `γ`. It is open by
`BaseChange.isOpen_regularElliptic` and
`SupercuspidalCutoff.isLocallyConstant_detOrd`. The Library lemma
`Langlands.JacquetLanglands.exists_isCompact_isClopen_subset`
(`Langlands.JacquetLanglands.LocalCharacter`) gives a compact open `K` with
`γ ∈ K ⊆ W`. On the level set of that determinant order the inverse
coefficient has compact support by
`SupercuspidalCutoff.hasCompactSupport_levelSet_coeff`
(`Langlands.BaseChange.SupercuspidalCutoffCoefficient`); call this support
`K'`. Conjugation preserves the determinant order. So if
`orbitCoefficient π v ℓ g` is nonzero at the class of `x` for some `g ∈ K`,
then `x⁻¹gx ∈ K'`. `exists_isCompact_ellipticConjugators`
(`Langlands.JacquetLanglands.EllipticConjugatorCompactness`), applied to `K`
and `K'`, gives a compact `R` containing a scalar multiple of every such `x`.
Hence these classes lie in the compact image `C` of `R` in `G/Z`.

The function `(g, q) ↦ orbitCoefficient π v ℓ g q` on `G × G/Z` is locally
constant by `SupercuspidalCutoff.isLocallyConstant_coeff` and
`continuous_conjugate`. Since `C` is compact, Mathlib's
`IsCompact.eventually_forall_of_forall_eventually` gives a neighborhood of
`γ` on which the function agrees with its value at `γ` at every point of
`C`. Outside `C` both functions vanish. The required `U` is the intersection
of `K` with an open subset of that neighborhood containing `γ`.
