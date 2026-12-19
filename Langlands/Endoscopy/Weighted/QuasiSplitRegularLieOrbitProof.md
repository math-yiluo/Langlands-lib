# Rational points of Galois-stable regular toral Lie orbits

Module `Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbitProof` gives two proofs of
[`Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbitRationalStatement`](QuasiSplitRegularLieOrbit.md).
They use opposite directions of conjugation between the given regular toral vector and a
point of the Kostant slice.

- `Langlands.Endoscopy.Weighted.quasiSplitRegularLieOrbitRational` uses `slice_conjugate`
  and `slice_fixed` to descend a slice point that a group element sends to the given vector.
- `Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbitProof.quasiSplitRegularLieOrbitRational`
  uses `exists_rational` to send the given vector to the slice and returns the inverse group
  element after descent.

In each namespace the theorem `quasiSplitRegularLieOrbitRational_of` derives the statement
from two hypotheses, both at universe `0`, the universe of the fields in the statement:

- `Langlands.GroupScheme.QuasiSplitClosurePinningStatement`: a quasi-split group over a
  field `F` of characteristic zero has a Galois-compatible pinning over an algebraic closure
  `K` (`GaloisCompatiblePinningData F K G`);
- `Langlands.GroupScheme.GaloisKostantSliceStatement`: for such a pinning, each
  `σ ∈ Aut(K/F)` maps the Kostant slice in `Lie(G_K)(K)` into itself.

Each `quasiSplitRegularLieOrbitRational` applies the reduction in its namespace to
`Langlands.GroupScheme.quasiSplitClosurePinning` (module
`Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof`) and
`Langlands.GroupScheme.galoisKostantSlice` (module
`Langlands.GroupScheme.Rational.GaloisKostantSliceProof`).

## Source

R. E. Kottwitz, *Transfer factors for Lie algebras*, Represent. Theory 3 (1999), 127–138,
§3.7 (p. 132) and §4.3 (pp. 134–135). For a quasi-split group with a `k₀`-splitting, Kottwitz
uses that Kostant's section `a + X₊` is defined over `k₀`: a regular element `H` of `t` whose
image in `t/W` is `k₀`-rational is conjugate to the `k₀`-rational point of the section with the
same image. Kostant's theorem is from B. Kostant, *Lie group representations on polynomial
rings*, Amer. J. Math. 85 (1963). The Lean proofs use the Library's Kostant section and
regular orbit theorems, show that the slice point is fixed by every `σ ∈ Aut(K/F)` and then
descend it.

## The regular open and the two pinnings

Fix `F` of characteristic zero, an algebraic closure `K`, a quasi-split `G`, a Galois
pinning `d` with split pinning `q = d.toSplitPinning`, and a regular `t ∈ Lie(T)(K)`. Write
`Z' = toralVector q t` in `Lie(G_K)(K)` and `Z` for its image in `Lie(G)(K)`. The adjoint
`G(K)`-orbit of `Z` is stable under `Aut(K/F)` by hypothesis.

1. **Kostant data.** `QuasiSplitClosurePinningStatement` gives a Galois-compatible pinning
   `D`; write `p = D.pinning`. Since `ringChar K = 0`, `GoodCharacteristic` holds for both
   pinnings. `Ngo.chevalleyRestriction` gives a characteristic map `χ = characteristicMapOf p e`,
   `Ngo.kostantSection` a Kostant section `ε` for it. Write `b` for the adjoint scheme action.
2. **Regularity** (`toral_mem_lieRegular`, `toralVector_range_subset`). For the toral tangent
   map of `toralTangent`, the root discriminant at `t` is the product of the root differentials
   `dα_i(t)` (`rootDiscriminant_val`), which is nonzero, hence a unit. By
   `IsCharacteristicMap.regularSemisimple_toral_iff`, `Z'` lies in the regular semisimple open,
   which `lieRegularSemisimpleProof` puts inside the regular open `lieRegular q b`.
3. **Change of pinning** (`lieRegular_eq`). The regular open is the interior of the locus
   where the fibre of the stabilizer has dimension equal to the rank of the character lattice
   of the pinning's torus. Over the algebraically closed `K` those ranks agree for any two
   split pinnings (`finrank_characterLattice_eq`, from `maximalTorusConjugacy` and
   `characterLattice.congr`). Hence `Z'` lies in `lieRegular p b`.

## Conjugation from the slice

In `Langlands.Endoscopy.Weighted.quasiSplitRegularLieOrbitRational_of` the adjoint action is
supplied by `(Lie.vectorActions G_K).adjointAction` and `adjoint_spec`.

1. **`slice_conjugate`.** By `Ngo.regularOrbit`, the orbit map of the Kostant section is
   smooth and surjective onto the regular open. Over `K`, `SmoothSectionOrbit.adjoint_conjugate`
   gives `g ∈ G_K(K)` with `Ad(g)(Y) = Z'`, where `Y = ε(χ(Z'))` lies in the Kostant slice
   (`IsKostantSection.mem`). `Lie.kernelBaseChangeLinearEquiv_adjoint` transports this to
   `Ad(g)(W) = Z`, with `W` the image of `Y` in `Lie(G)(K)`.
2. **`slice_fixed`.** For `σ ∈ Aut(K/F)`, stability of the orbit gives `g₁` with
   `Ad(g₁)(σZ) = Z`. Naturality of the adjoint action (`adjoint_naturality`) gives
   `Ad(σg)(σW) = σZ`, so `Ad(g⁻¹ g₁ σg)(σW) = W`. By `adjoint_transfer` this relation holds in
   `Lie(G_K)(K)` between `σY` (`Lie.baseChangeGaloisEquiv F K G σ Y`, corresponding to `σW` by
   `Lie.baseChangeGaloisEquiv_apply`) and `Y`, so `σY` and `Y` have the same image under `χ`
   (`IsCharacteristicMap.adjoint_eq`). `GaloisKostantSliceStatement` puts `σY` in the slice.
   Two slice points of the same characteristic are equal (`slice_eq`, from `IsKostantSection`),
   so `σY = Y` and `σW = W`.
3. **Descent.** `K/F` is Galois (`IsAlgClosure.isGalois` in characteristic zero), so
   `Lie.exists_lieKernelMapLinear_eq_of_fixed` gives `Y₀ ∈ Lie(G)(F)` with image `W` and
   `Ad(g)(Y₀_K) = Z`.

## Conjugation to the slice

In `QuasiSplitRegularLieOrbitProof.exists_rational` the action is `Lie.adjointAction G_K`
with `Lie.adjointAction_act_vectorPoints G_K`.

1. **The slice point.** Let `Y = ε(χ(Z'))`, so `χ(Y) = χ(Z')`. Both `Z'` and `Y` are regular,
   the latter by `regularOrbit` (`range_section`). Conjugacy of regular points with the same
   characteristic (`adjoint_conjugate`) gives `g ∈ G_K(K)` with `Ad(g)(Z') = Y`.
2. **Galois invariance.** Transport vectors and group elements by `Lie.kernelBaseChangeLinearEquiv`
   and `Lie.affineBaseChangeEquiv`. The orbit of the image of `Y` is that of `Z`, hence is
   `σ`-stable (`galois_conj`). The coefficient action corresponds to `Lie.baseChangeGaloisEquiv`
   (`kernelBaseChange_galois`). Thus `σY` is conjugate to `Y` (`adjoint_transfer`) and has the
   same characteristic (`IsCharacteristicMap.adjoint_eq`). It lies in the slice by
   `GaloisKostantSliceStatement`, so the section property gives `σY = Y`.
3. **Descent.** Again `Lie.exists_lieKernelMapLinear_eq_of_fixed` gives `Y₀ ∈ Lie(G)(F)`
   corresponding to `Y`. Now `Ad(g⁻¹)(Y₀_K) = Z`.

The auxiliary lemmas `adjoint_mul_apply` and `adjoint_inv_apply` rewrite the adjoint action of
products and inverses. `adjoint_transfer` takes a relation between images in `Lie(G)(K)` back
to `Lie(G_K)(K)` for the corresponding group element.
