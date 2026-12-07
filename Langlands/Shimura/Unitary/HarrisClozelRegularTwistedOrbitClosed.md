# Closed twisted orbits with regular norm in the complex matrix group

`twistedOrbitFunction_integrable_of_isClosed` in `Langlands.TraceFormula.TwistedOrbitHomeomorph` makes the twisted orbit function of a compactly supported continuous test integrable once the twisted orbit is closed. This module proves such closedness in the complex matrix group for the twist `y ↦ τ(y)⁻¹` defined by a real algebra involution `τ`, whenever the twisted norm is regular. Twisted orbital integrals at points with regular twisted norm occur in the geometric side of the twisted trace formula, and the closedness of these orbits is standard. The proof here is derived and does not follow a particular text.

Notation, from `HarrisClozelRealPlaceInputs`: `MatrixAlgebra n` is `Unit → Matrix (Fin n) (Fin n) ℂ`, `ComplexGroup n` its group of units with the units topology, `matrixOf g` the matrix of a unit `g`, and `IsRegular g` says that the characteristic polynomial of `matrixOf g` is separable. The number `n : ℕ` is arbitrary. `τ : AlgebraInvolution ℝ (MatrixAlgebra n)` is an `ℝ`-linear, unital, multiplication-reversing involution, with no further assumption. `τ.inverseUnits` is the automorphism `y ↦ τ(y)⁻¹` of `ComplexGroup n`, `τ.twistedNorm g = g τ(g)⁻¹`, and `twistedConj θ y g = y⁻¹ * g * θ y`. Inside the module, second countability of `MatrixAlgebra n`, its opposite and `ComplexGroup n`, and local compactness of `MatrixAlgebra n`, are private local instances.

## Conjugacy classes of regular units

- `continuous_matrixOf`: `matrixOf` is continuous on `ComplexGroup n`.
- `isClosed_setOf_charpoly_eq p`: the units whose matrix has characteristic polynomial `p` form a closed set. It is the intersection over `t : ℂ` of the closed sets `{m | det (t - matrixOf m) = p(t)}`.
- `charpoly_matrixOf_conj y a`: `y⁻¹ a y` and `a` have the same characteristic polynomial.
- `exists_conj_eq_of_charpoly_eq`: if `a` is regular and `b` has the characteristic polynomial of `a`, then `y⁻¹ a y = b` for some unit `y`. Both matrices have cyclic bases (`regularCyclicBasis` in `Langlands.BaseChange.RegularCyclicBasis`), and `cyclicBasis_conjugator` conjugates one to the other.
- `conjugacyClass_eq_setOf_charpoly` and `isClosed_conjugacyClass`: for regular `a`, the conjugacy class `TwistedOrbit (ContinuousMulEquiv.refl _) a` is the set of units with the characteristic polynomial of `a`, so it is closed.
- `exists_nhds_conj_mem a ha hU`: local sections of conjugation. For regular `a` and a neighbourhood `U` of `1`, there is a neighbourhood `V` of `a` such that every `m ∈ V` with the characteristic polynomial of `a` equals `y⁻¹ a y` for some `y ∈ U`. The class of `a` is closed, so `twistedOrbitHomeomorph` identifies it with the quotient of `ComplexGroup n` by the centralizer of `a`, and the quotient map is open.

## Continuity of the twist

- `continuous_algebraInvolution τ`: `τ` is continuous, being linear on a finite-dimensional real space.
- `continuous_inverseUnits τ`: `y ↦ τ(y)⁻¹` is continuous on `ComplexGroup n`.

## Closed twisted orbits

- `complexTwistedOrbit τ g` (definition): the twisted orbit of `g`, the range of `y ↦ twistedConj τ.inverseUnits y g = y⁻¹ g τ(y)⁻¹`.
- `isClosed_twistedOrbit_of_isRegular τ g hr`: if `hr : IsRegular (τ.twistedNorm g)`, then `complexTwistedOrbit τ g` is closed.

Write `O` for the orbit and `h = τ.twistedNorm g`. Twisted conjugation by `y` conjugates the twisted norm by `y` (`twistedNorm_twistedConj`), so every point of `O` has a norm with the characteristic polynomial of `h`. The proof has three steps.

1. Points of the closure of `O ∩ {N = h}` lie on `O`. Let `ρ(x) = g τ(x) g⁻¹`, a continuous linear map with `ρ(1) = 1` and `ρ(x²) = ρ(x)²`. By `twistedNorm_mul_left_eq_iff`, the units with norm `h` are the translates `t g` with `ρ(t) = t`, and such `t` commute with `h` (`commute_twistedNorm_of_twistLinear_eq`). Since `h` is regular, its centralizer consists of polynomials in `h` (`regularMatrixCentralizerAlgebra` in `Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof`), so these `t` commute with each other. A private lemma, proved with the inverse function theorem for `x ↦ x²` at `1`, whose derivative is multiplication by `2`, shows that every point fixed by `ρ` near `1` is the square of a point fixed by `ρ`. Let `z` lie in the closure, so `z` has norm `h`, and take `w ∈ O` with norm `h` and `z w⁻¹` close to `1`. Then `z w⁻¹` is fixed by `ρ`, so `z w⁻¹ = t²` with `ρ(t) = t`, and the commutation gives `z = twistedConj τ.inverseUnits t⁻¹ w ∈ O`.
2. Points of the closure of `O` with norm `h` lie on `O`. Near such a point `z`, a point `o ∈ O` has norm near `h` with the characteristic polynomial of `h`. By `exists_nhds_conj_mem` that norm is `y⁻¹ h y` with `y` near `1`, so `twistedConj τ.inverseUnits y⁻¹ o` lies in `O ∩ {N = h}` and near `z`. Hence `z` lies in the closure of `O ∩ {N = h}`, and step 1 applies.
3. Every point `z` of the closure of `O` lies on `O`. The norm of `z` has the characteristic polynomial of `h`, because that set is closed (`isClosed_setOf_charpoly_eq`). By `exists_conj_eq_of_charpoly_eq` it equals `c⁻¹ h c` for some unit `c`. Then `twistedConj τ.inverseUnits c⁻¹ z` lies in the closure of `O` and has norm `h`, so it lies on `O` by step 2, and twisted conjugation by `c` returns `z` to `O`.
