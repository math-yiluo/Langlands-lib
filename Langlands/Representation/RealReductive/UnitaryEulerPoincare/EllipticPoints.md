# Regular elliptic points of `GL_n(ℂ)`, `U(p, q)` and twisted norms

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.EllipticPoints` proves
the facts about regular elliptic points that the proof of
`Langlands.RealReductive.UnitaryEulerPoincareAssociationStatement` uses. The vocabulary
(`ComplexGroup n`, `MatrixAlgebra n`, `ClozelRealPlace.IsRegular`, `ClozelRealPlace.IsElliptic`)
is that of `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs`. A point is regular when its
characteristic polynomial is separable and elliptic when all its eigenvalues have absolute
value `1`. The involution is `σ(X) = J X* J` with `J = signatureMatrix n p`.

## Results

- `charpoly_eq_of_isConj` and `isRegular_iff_and_isElliptic_iff_of_isConj`: conjugate points have
  the same characteristic polynomial, so regularity and ellipticity are conjugation invariant.
- `exists_map_univ_eq_roots` and `charpoly_diagonal_eq_of_map_eq_roots`: over `ℂ` the roots of a
  characteristic polynomial can be listed by `Fin n`, and the diagonal matrix of that list has the
  same characteristic polynomial.
- `unitDiagonal d hd`: the diagonal point with entries `d k` of absolute value `1`;
  `unitDiagonal_mem_unitary σ hσ`: it lies in `U(p, q) = σ.unitary`, because `J` is diagonal.
- `exists_isConj_unitDiagonal`: a regular elliptic point is conjugate to such a diagonal point.
  The roots `d k` have absolute value `1` by ellipticity, and a regular point is conjugate to every
  point with the same characteristic polynomial (`exists_conj_eq_of_charpoly_eq`,
  `Langlands.Shimura.Unitary.HarrisClozelRegularTwistedOrbitClosed`), in particular to the
  diagonal matrix of its roots.
- `exists_isConj_unitary σ hσ`: hence a regular elliptic point is conjugate to a point of `U(p, q)`.
- `twistedNorm_of_mem_unitary`: for `δ` in the unitary group, `θ(δ) = σ(δ)⁻¹ = δ`, so the twisted
  norm `N δ = δ θ(δ)` is `δ²`.
- `exists_isConj_twistedNorm σ hσ`: a regular elliptic point `g` is conjugate to a twisted norm.
  Take `g` conjugate to `diag(e_k)` with `|e_k| = 1`, choose square roots `|s_k| = 1`, and put
  `δ = diag(s_k) ∈ U(p, q)`; then `N δ = δ² = diag(e_k)`.

## Sources

The statement of these facts is in the derivation section of the Markdown page of
`UnitaryEulerPoincareAssociationStatement` (items *Elliptic regular points* and *Every regular
`γ ∈ U` is a norm*). For the elliptic torus at a regular elliptic norm see Clozel,
*Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), printed pp. 124–125 (proof of Lemma 4.5). The proofs here are
elementary linear algebra and follow none of these texts line by line.
