# Central scalars of the compact-place tensor product at each matrix place

Let `G = HarrisUnitaryGroup (m + 2) I d`, with `I : Type` finite and `I₀ = {i : I // i ≠ d}`, and let `T = harrisCompactTensorDiscreteSeries wt hwt e c` be the ball discrete series at the distinguished place `d` tensored with the unitarized highest-weight action at the places of `I₀` (module `Langlands.Shimura.Unitary.HarrisCompactTensorDiscreteSeries`). Its Lie action on the `K`-finite vectors is `δ = harrisCompactTensorLie wt hwt e c`. For each place `i`, `KottwitzReal.harrisMatrixPlaceLie (m + 2) I i` (module `Langlands.Shimura.PEL.HarrisKottwitzMatrixPlaceTests`) includes `𝔤𝔩_{m+2}(ℂ)` as the factor at `i`, with row and column indices reversed. Composing with `δ` and extending to the enveloping algebra gives an action of `U(𝔤𝔩_{m+2}(ℂ))` at each place.

This module shows that if an element `z` of the centre of `U(𝔤𝔩_{m+2}(ℂ))` acts at a place by a scalar `s`, then `s` is the value at `z` of an explicit character of the centre:

- at a compact place `j`, the lower Verma character (`VermaShifted.character`) of the reversed highest weight `p ↦ hwWeight e j p.rev + c j` of the factor at `j` (`harrisCompactTensorLie_place_character`);
- at the distinguished place, the character of `harrisBallRightWeight wt` evaluated at the transpose `VermaShifted.transposeCenter z` (`harrisCompactTensorLie_place_distinguished`).

Mathematically this is the standard computation of an infinitesimal character from a highest-weight vector: a central element acts on a vector killed by the strictly lower matrix units, on which the diagonal units act by scalars, through the Harish-Chandra projection, that is, by the Verma character of those scalars (`VermaShifted.character_action`, module `Langlands.Representation.Archimedean.LowerVermaShiftedCharacter`). At the distinguished place the holomorphic discrete series has no convenient highest vector in this sense; instead a nonzero functional is used, and the transposed statement `VermaShifted.eq_rightCharacter_of_smul_one` (module `Langlands.Representation.Archimedean.RightVermaCharacter`) applies to a functional `ℓ` with `ℓ ∘ E_{π p, π q} = 0` for `p < q` and `ℓ ∘ E_{π p, π p} = λ p • ℓ`, for a permutation `π` of the indices.

## The ball derivative depends only on the distinguished coordinate

Section variables: a ball section weight `W`, a regular Levi action `τ` with `hW` relating them, and for the second and third results a finite-dimensional nontrivial `F` with `τ` irreducible on the stabilizer.

- `ballPolynomialLieAction_eq_zero`: if `Y.matrices d = 0`, the complexified Lie action `ballPolynomialLieAction W τ hτ hW Y` on weighted polynomials is zero. By `ballPolynomialDomain_linear_ext` it suffices to compare on the spanning polynomials, where `ballPolynomialComplexDerivative_apply_polynomial` expresses the action through `Y.matrices d` only; so `Y` acts as `0` does.
- `ballUnitaryCompactFiniteLieAction_apply`: the identification `ballUnitaryCompactFiniteEquiv` of the `K`-finite vectors of the ball model with the polynomial model intertwines `ballUnitaryCompactFiniteLieAction` with `ballPolynomialLieAction` (by definition of the former as a transport).
- `ballUnitaryCompactFiniteLieAction_eq_zero`: consequently the Lie action on `K`-finite vectors vanishes when `Y.matrices d = 0`.

## Matrix units at a reversed place

- `matrices_harrisMatrixPlaceLie_single i p q`: `harrisMatrixPlaceLie (m + 2) I i (E_pq)` has matrices `Pi.single i (E_{p.rev, q.rev})`, the matrix unit at place `i` with reversed indices.

## The right weight of the ball highest functional

- `harrisBallRightWeight wt : Fin (m + 2) → ℂ` sends `0` to the negative-line weight `harrisBallNegativeWeight wt = wt 0 + m + 1` and `i.succ` to the positive-block weight `harrisBallPositiveWeight wt i.rev = wt (i.rev.succ) - 1` (simp lemmas `harrisBallRightWeight_zero`, `harrisBallRightWeight_succ`). These are the scalars by which the diagonal matrix units at `d`, taken in the order `m + 1, 0, 1, …, m`, act on the ball highest functional.
- `character_harrisBallRightWeight μ`: for the ball weight `j ↦ -μ (j.rev)`, the characters of `harrisBallRightWeight (fun j => -μ j.rev)` and of `p ↦ -μ p` coincide. Proof: `VermaShifted.character_eq_iff` with the permutation `(finRotate (m + 2)).symm`, which sends `0` to `m + 1` and `i + 1` to `i`; the shifted weights `λ p + p` agree after this permutation by a direct computation.

## Compact places

From here on `wt : Fin (m + 2) → ℤ` is antitone, `e : I₀ → Fin (m + 2) → ℕ`, `c : I₀ → ℤ`, `Q = harrisCompactPlaceBasis e c` and `v₀ = hwVector e` (mapped to `ℂ`). The `K`-finite vectors of `T` are identified with tuples of `K`-finite vectors of the ball model by `matrixTensorFiniteEquiv`; the vector attached to `w` below is the tuple `(Q v₀)_k • w`, the tensor product `Q v₀ ⊗ w`.

- `harrisBallDiscreteSeriesLie_eq_zero`, `harrisCompactPlaceLie_eq_zero`: the ball factor's Lie action vanishes on `Y` with `Y.matrices d = 0`, and the compact factor's Lie action vanishes on `Y` with zero coordinates at all places of `I₀`.
- `harrisCompactTensorLie_apply_hwVector`: if `X.matrices d = 0` and `hwTwistLie e c` of the coordinates of `X` at `I₀` has `v₀` as eigenvector with eigenvalue `s`, then `δ X (Q v₀ ⊗ w) = s • (Q v₀ ⊗ w)`. The ball factor contributes nothing, and the compact factor's Lie action is `hwTwistLie` conjugated by `Q`.
- `exists_ne_zero_harrisBallFinite`: the space of `K`-finite vectors of the ball model contains a nonzero vector, because `ballHighestFunctional` is a nonzero functional on the polynomial model.
- `harrisCompactPlace_matrices_single`: restricting `Pi.single j.val N` to the places of `I₀` gives `Pi.single j N`.
- `harrisCompactTensorLie_place_unit j hpq w`: for `q ≤ p`, the reversed matrix unit `E_pq` at the compact place `j` acts on `Q v₀ ⊗ w` by `hwWeight e j p.rev + c j` if `p = q`, and by `0` otherwise. After the reversal the unit is `E_{p.rev, q.rev}` with `p.rev ≤ q.rev`, an upper triangular element, on which `hwTwistLie_mulVec_hwVector` gives the eigenvalue. The cases `q < p` and `p = q` are `harrisCompactTensorLie_place_unit_of_lt` and `harrisCompactTensorLie_place_unit_self`.
- `lift_harrisCompactTensorLie_place_unitU`: the enveloping-algebra extension sends the generator `unitU (m + 2) p q` to `δ` of the reversed matrix unit at the place.
- `harrisCompactTensorLie_place_character j z hs`: if `z` acts at the compact place `j` by `s`, then `s = VermaShifted.character (m + 2) (fun p => hwWeight e j p.rev + c j) z`. Proof: `VermaShifted.character_action` applied to the nonzero vector `Q v₀ ⊗ w`, with `w ≠ 0` from `exists_ne_zero_harrisBallFinite`, and cancellation of the scalar on this vector.

## The distinguished place

- `harrisCompactTensorHighestFunctional wt hwt e c i₀`: the functional on the `K`-finite vectors of `T` that takes coordinate `i₀` of the tuple, passes to the polynomial model by `ballUnitaryCompactFiniteEquiv`, and applies `ballHighestFunctional`. It is nonzero (`harrisCompactTensorHighestFunctional_ne_zero`), as the tuple with a single nonzero coordinate shows.
- `matrixTensorFiniteEquiv_harrisCompactTensorLie`: for `X` with zero coordinates at all places of `I₀`, `δ X` acts coordinatewise through the ball Lie action.
- `harrisCompactTensorHighestFunctional_comp`, `harrisCompactTensorHighestFunctional_comp_unit`: a relation `ℓB ∘ D X = a • ℓB` for the ball highest functional `ℓB` and the polynomial Lie action `D` transfers to `ℓT i₀ ∘ δ X = a • ℓT i₀`; in particular for the image of `unitU (m + 2) p q` at the place `d`.
- `harrisBallHighestFunctional_comp_rotated`: let `ρ = (finRotate (m + 2)).symm`. For `p ≤ q` and `Y` with `Y.matrices d = E_{ρ p, ρ q}`, `ℓB ∘ D Y = (if p = q then harrisBallRightWeight wt p else 0) • ℓB`. This is `ballHighestFunctional_comp_lie` (module `Langlands.Shimura.Unitary.HarrisBallHighestFunctional`): its hypotheses (upper triangular on the first `m + 1` coordinates, zero last column above the diagonal) hold for these units, and its scalar `k · Y_{last,last} + Σ_i (s - hwWeight eB i) · Y_{ii}` is evaluated with `harrisBallWeightExponents_weight`.
- `matrices_harrisMatrixPlaceLie_rotated`: with the permutation `π = ρ.trans Fin.revPerm`, the reversed unit `E_{π p, π q}` at `d` has coordinate `E_{ρ p, ρ q}` at `d`.
- `harrisCompactTensorHighestFunctional_comp_rotated`: for `p ≤ q`, `ℓT i₀ ∘ (unitU (π p) (π q) acting at d) = (if p = q then harrisBallRightWeight wt p else 0) • ℓT i₀`.
- `harrisCompactTensorLie_place_distinguished z hs`: if `z` acts at `d` by `s`, then `s = VermaShifted.character (m + 2) (harrisBallRightWeight wt) (VermaShifted.transposeCenter (m + 2) z)`, by `VermaShifted.eq_rightCharacter_of_smul_one` with the permutation `π`, the weight `harrisBallRightWeight wt` and the nonzero functional `ℓT i₀`.
