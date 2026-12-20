# Integers of finite extensions of the maximal unramified extension

Lean module: `Langlands.Galois.Local.OverUnramifiedIntegers`, namespace
`Langlands.LocalGalois.Separable`.

Let `F` be a nonarchimedean local field, `F^sep = SeparableClosure F`, `F^nr`
the inertia fixed field `inertiaFixedField F` with valuation ring
`O = fixedFieldIntegers F`, and `E` an intermediate field of `F^sep / F^nr`
(`E : IntermediateField (inertiaFixedField F) (SeparableClosure F)`).

## Definitions and instances

- `overValuation F E`: the valuation `sepClosureValuation F` of `F^sep`
  restricted to `E`; `overIntegers F E`: its valuation ring `O_E`.
  `mem_overIntegers_iff`: `x ∈ O_E` exactly when `x` lies in
  `sepClosureIntegers F`.
- The valuation of `F^nr` extends to `overValuation F E`
  (`overValuation_extends`), which gives the algebra `O → O_E`
  (`overIntegers_algebra`); it is a local homomorphism
  (`overIntegers_isLocalHom`). `O` acts on `E` through `F^nr`, compatibly with
  `O_E` (`fixedFieldIntegers_algebra_over` and the two scalar towers).

## Results

- `isIntegral_of_mem_overIntegers` and `overIntegers_isIntegralClosure`: `O_E`
  is the integral closure of `O` in `E`. An element of valuation at most one is
  integral over `𝒪[F]` (`SepClosed.isIntegral_iff_mem_closureIntegers`), hence
  over `O`; conversely `O_E` is integrally closed and contains the image of `O`.
- `overIntegers_henselian`: `O_E` is Henselian. A monic polynomial over `O_E`
  with a simple residue root has a root `a` in the Henselian valuation ring of
  `F^sep` (`sepClosed_henselian`). Every automorphism of `F^sep` over `F` that
  fixes `E` fixes `F^nr`, so it lies in the inertia group
  (`mem_separableInertia_of_mem_fixingSubgroup`) and acts trivially on residues;
  it maps `a` to a root with the same simple residue, hence fixes `a`. By the
  infinite Galois correspondence (`InfiniteGalois.fixedField_fixingSubgroup`)
  `a ∈ E`. This is the argument of `fixedFieldIntegersIsHenselian` for `F^nr`.

For `E` finite over `F^nr`:

- `overIntegers_isSeparable`: `E` is separable over `F^nr`.
- `overIntegers_isNoetherianRing`: `O_E` is Noetherian, as the integral closure
  of the discrete valuation ring `O` in a finite separable extension
  (`IsIntegralClosure.isNoetherianRing`). So `O_E` is a discrete valuation ring.
- `overIntegers_residue_bijective`: the map of residue fields
  `κ(O) → κ(O_E)` is bijective, since `O_E` is finite over `O` and `κ(O)` is
  algebraically closed (`fixedFieldResidueIsAlgClosure`,
  `IsAlgClosed.algebraMap_bijective_of_isIntegral`).
- `overIntegers_residue_surjective`: `O → κ(O_E)` is surjective.
- `overIntegers_residue_isAlgClosed`: `κ(O_E)` is algebraically closed.

Thus `O_E` is a strictly Henselian discrete valuation ring with the residue
field of `O`.

## Provenance

These are the standard facts that a finite extension of a Henselian discretely
valued field has a Henselian discrete valuation ring, the integral closure of
the base ring, with algebraic residue field extension; see J.-P. Serre,
*Local Fields* (1979), Chapter I, §4, Proposition 8, and Chapter II, §2. The
proofs here use the Library's separable inertia field, its arithmetic
(`separableUnramifiedArithmetic`, `fixedFieldResidueIsAlgClosure`) and
Mathlib's integral closure theorems.
