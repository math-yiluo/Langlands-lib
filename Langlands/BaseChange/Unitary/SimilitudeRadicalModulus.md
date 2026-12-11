# The Haar modulus of a diagonal similitude on a standard radical

The module `Langlands.BaseChange.Unitary.SimilitudeRadicalModulus` computes the Haar
modulus of conjugation by a diagonal similitude on a standard radical of a similitude model
`C : SimilitudeModel S n`. It then identifies the elementary trace density of a positive
elementary parameter with `rootDensity`.

Notation is as in `SimilitudeRadicalCayley.md`: `R = ∀ w, Matrix (Fin n) (Fin n) (B w)`,
`x ↦ x*` the involution, `F k = C.addRadicalFiltration P k` the block height filtration,
`cb_w = (P.blocks w).coordinateBlock`, and `t_{w,i}` the diagonal entries of
`C.matrixUnit t` for `t ∈ C.T`.

## Main theorem

`elementaryTraceDensity_centralLevi`: let `S` be a Hausdorff topological ring, `n ≠ 0`, and
`p : C.PositiveElementaryParameter π`. Then
`Jacquet.elementaryTraceDensity (C.standardRadical p.shape) (C.standardLevi p.shape) _ _
p.centralLevi.val = p.rootDensity`. Explicitly, the inverse of the Haar modulus of
conjugation by `t = p.t` on the standard radical is
`√(∏_w ∏_{i < j} |t_{w,j} / t_{w,i}|_w)`.

## Steps

1. **Lie algebra.** `mulEquivHaarChar_normalizerConj_eq_antiRadical`: for `t ∈ C.T`
   normalizing the radical `N`, and any Borel measurable structure and local
   compactness on `N`,
   `mulEquivHaarChar (HaarModulus.normalizerConj N ⟨t, hN⟩) =
   addEquivAddHaarChar (C.antiRadicalConj P ht)`. This is
   `mulEquivHaarChar_eq_addEquivAddHaarChar_of_triangular` of
   `Langlands.HarmonicAnalysis.GradedTriangularModulus`. It is applied to the Cayley
   homeomorphism `radicalCayleyHomeomorph`, the height grading `heightGrading` with rank
   the height, the triangularity `heightGrading_triangular`, and the intertwining
   `radicalCayley_normalizerConj`. All four are from `SimilitudeRadicalCayley`.

2. **A skew scalar.** `skewScalar` is a vector `δ = (δ_w)` with all components nonzero and
   `c_w (δ_{w̄}) = -δ_w` (`skewScalar_conj`, `skewScalar_ne_zero`). If `w̄ ≠ w`, then
   `δ_w = ±1` according to an auxiliary order on the indices (`indexOrder`). If `w̄ = w`,
   then `δ_w = y - c(y)` for an element `y` not fixed by the conjugation, which exists
   because the extension is quadratic (`exists_conj_ne`, from `C.unitary.unramified`).
   The scalar matrix `skewMatrix` of `δ` is central with `skewMatrix* = -skewMatrix`
   (`involution_skewMatrix`).

3. **Doubling.** `symRadical P` is the self-adjoint part `{x ∈ F 1 | x* = x}`.
   Multiplication by `δ` is a topological additive isomorphism
   `symAntiEquiv : symRadical P ≃ₜ+ antiRadical P` commuting with conjugation by `t`
   (`antiRadicalConj_symAntiEquiv`). Next, `x ↦ ((x - x*)/2, (x + x*)/2)` gives
   `antiSymEquiv : antiRadical P × symRadical P ≃ₜ+ F 1`, also compatible with conjugation
   (`radicalFiltrationConj_antiSymEquiv`). By `addEquivAddHaarChar_eq_mul_of_prod` and
   `addEquivAddHaarChar_eq_of_transport`, `addEquivAddHaarChar_radicalFiltrationConj` shows
   that the modulus of conjugation on `F 1` is the square of the modulus on
   `antiRadical P`.

4. **Coordinates.** `radicalEntries P` is the finite type of triples `(w, i, j)` with
   `cb_w i < cb_w j`. `radicalEntryEquiv` identifies `∀ q, B q.w` with `F 1` by placing the
   entries above the block diagonal. In these coordinates conjugation by `t` multiplies the
   entry `(w, i, j)` by the unit `t_{w,i} (t⁻¹)_{w,j} = t_{w,i} / t_{w,j}`
   (`radicalFiltrationConj_radicalEntryEquiv`, `radicalEntryUnit`). Left multiplication
   by a unit `a` of `B w` has Haar modulus `|a|_w` (`addEquivAddHaarChar_unitMulLeft`). This
   is `Langlands.AllField.HarmonicAnalysis.padicScalarHaarScaling` with
   `addEquivAddHaarChar_eq_of_smul_map`. By `addEquivAddHaarChar_eq_prod_of_coordinates`,
   `addEquivAddHaarChar_radicalFiltrationConj_eq_prod` gives the modulus on `F 1` as
   `∏_{cb_w i < cb_w j} |t_{w,i} / t_{w,j}|_w`.

5. **Root density.** `prod_radicalEntries_eq` rewrites the product over `radicalEntries P`
   as a product over all `(w, i, j)`. `rootDensity_term_eq` compares it termwise with
   `rootDensity`. If `cb_w i < cb_w j`, then `i < j` (`coordinateBlock_mono`), and the two
   terms are inverse. If `i < j` but `cb_w i = cb_w j`, then `t_{w,i} = t_{w,j}`, because
   the weights of `p` agree on a block (`p.weight_eq_iff`, `p.diagonal`), and the term is
   `1`. So `rootDensity_prod_eq` says that the product in `rootDensity` is the inverse of the
   modulus on `F 1`, that is, of the square of the modulus on the radical.
   `elementaryTraceDensity_centralLevi` unfolds `elementaryTraceDensity` through
   `HaarModulus.closedRestrictCharacter` to the modulus of step 1 and takes square roots.

The module also proves the topological facts used: `R` is locally compact and second
countable, and `F k`, `antiRadical P`, `symRadical P` and the height pieces are closed. Their
locally compact, second countable Borel structures are local instances.

## Provenance

The modulus of conjugation on a unipotent radical is the absolute value of the determinant of
the adjoint action on its Lie algebra. `elementaryTraceDensity` is the inverse of this
modulus. It is the density in the elementary trace formula of Labesse, *Fonctions
élémentaires et lemme fondamental pour le changement de base stable*, Duke Math. J. 61
(1990), §3, Prop. 4. The definition `rootDensity` of
`Langlands.BaseChange.Unitary.SimilitudeElementaryTrace` writes the density as the square
root of a product over all coordinate pairs `i < j`. That product counts the skew-adjoint
radical twice, which is the doubling of step 3. The Lean proof computes the modulus through
the Cayley transform and explicit coordinates as described above, not through a determinant.
