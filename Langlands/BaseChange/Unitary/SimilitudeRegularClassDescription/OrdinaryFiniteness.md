# Finitely many conjugacy classes in a regular stable class

This module proves the eleventh clause of `UnramifiedSimilitudeRegularClassDescription`,
`SimilitudeModel.nonempty_ordinaryRepresentatives`. The elements stably conjugate to a
regular semisimple similitude `γ` admit a finite family of representatives of their
conjugacy classes (`ConjugacyRepresentatives` for the identity twist).

## The regular centralizer

Let `U` be the unitary datum of the model and `g` a regular semisimple element of its ambient
unit group `U.H`.

- `unitCentralizer g`, `mem_unitCentralizer_iff`: the centralizer of `g` in `U.H`.
- `unitCentralizerCommGroup`: this centralizer is commutative, by
  `commute_of_commute_regular`.
- `nonempty_unitCentralizer_mulEquiv`: the centralizer is isomorphic to `∏_w (B_w[X]/(P_w))ˣ`,
  where `P_w` is the characteristic polynomial of the component `g_w`. For each `w`,
  `regularMatrixCentralizerAlgebra` provides an injective evaluation `B_w[X]/(P_w) → M_n(B_w)`
  whose image is the commutant of `g_w`. The units of the product therefore map bijectively
  onto the units commuting with `g`.
- `powerClassFinite_unitCentralizer`: for `m ≠ 0` the centralizer has finitely many `m`-th
  power classes and finitely many elements of order dividing `m`. Each `B_w[X]/(P_w)` is a
  finite étale, hence reduced, algebra over the local field `B_w`. So
  `PowerClassFinite.finiteAlgebra` and `PowerClassFinite.pi` from the module `PowerClasses`
  apply.

## Counting classes

`adjoint_commute` shows that the adjoint of a unit commuting with the matrix of a similitude
again commutes with it, because the similitude equation gives `γ* = μ(γ) γ⁻¹`. On the
commutative centralizer, the adjoint is therefore an automorphism, `centralizerAdjoint`.

For `nonempty_ordinaryRepresentatives`, each element `x` of the stable class gets a Gram
parameter `a_x` (`exists_regularGram`), a self-adjoint unit of the centralizer. Fix one
element `x₀`. The code of `x` is the class of `a_x a_{x₀}⁻¹` in `Z / Z²`, where `Z` is the
subgroup of the centralizer fixed by the adjoint. `Z / Z²` is finite by
`finite_fixedFamily_sqClasses`. If two codes agree, then `a_{x'} = a_x v²` with `v ∈ Z`, that
is, `a_{x'} = v* a_x v`. The Gram parameters are then equivalent with `s = 1` and `t = v`.
By `isConjugate_iff_isEquivalentRegularGram`, `x` and `x'` are conjugate, since both have
multiplier `μ(γ)`. Finally, `nonempty_representatives_of_codes` turns the finite code into
a finite family of representatives.

The finiteness of the rational classes inside a stable class follows Labesse, Astérisque 257
(1999), §2.5. There the classes are parametrized by a finite cohomology set of the
centralizer; here the parametrization is by Hermitian square classes.
