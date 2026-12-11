# Finitely many twisted classes among the norms of a regular element

This module proves the twelfth clause of `UnramifiedSimilitudeRegularClassDescription`,
`UnramifiedSimilitudeDatum.nonempty_twistedRepresentatives`. The norms of a regular
semisimple base similitude `γ` admit a finite family of representatives of their twisted
conjugacy classes (`ConjugacyRepresentatives` for the cyclic action).

## An abstract count

`exists_twistedParameterCode` works in a commutative group `T` with automorphisms `θ` and `ι`,
where `ι` is an involution commuting with `θ`. It also uses a commutative group `L` with an
automorphism `g`, and a homomorphism `λ : L → T` with `θ λ = λ g` and `ι λ = λ`. Suppose that
`T` and `L` have finitely many `d`-th power classes and `d`-torsion elements, and that `T`
has finitely many square classes and `2`-torsion elements. Consider a family of parameters
`(a, b, c)` with `ι(a) = a` and `ι(b) a b = λ(c) θ(a)`, where all the `b` have the same
cyclic norm `N_θ(b) = ∏_{i<d} θ^i(b)` and all the `c` the same `N_g(c)`. The lemma gives a
code with values in a finite set such that equal codes give `a' = λ(s) ι(t) a t`,
`b' = t⁻¹ b θ(t)` and `c' = c s / g(s)` for some `s` and `t`.

The proof fixes a base parameter `(a₀, b₀, c₀)`.

1. The quotients `b/b₀` and `c/c₀` have cyclic norm one. `exists_cyclicCode` from the module
   `PowerClasses` gives them finite codes, and equal codes mean that the quotients differ by
   coboundaries.
2. For each value of this first code, choose a parameter `(a*, b*, c*)` with that code. Then
   `b* = b θ(u_b) u_b⁻¹` and `c* = c g(u_c) u_c⁻¹`.
3. The element `w = λ(u_c)⁻¹ ι(u_b) u_b a a*⁻¹` is fixed by `ι` and by `θ`. Fixedness by `θ`
   uses the two Gram equations and the commutation of `θ` with `ι`. The second code is the
   class of `w` modulo squares in the subgroup fixed by `θ` and `ι`, which is finite by
   `finite_fixedFamily_sqClasses`.
4. If both codes agree, then `w' = w v²` with `v` fixed. Take `s = u_c' u_c⁻¹` and
   `t = u_b v u_b'⁻¹`.

The identities in a commutative group are checked by `abel` after passing to `Additive`, with
`eq_of_eq_of_mul_inv` to use one known equality.

## The unitary similitude case

- `degree_ne_zero`: the cyclic degree is positive, since it is the rank of the nonzero
  algebra `L` over `F`.
- `ambientAction_scalarUnits`: the generator acts on scalar units through the cyclic
  algebra, by `coefficientAction_scalar`.
- `cyclicNormHom_scalar`: the cyclic norm on `Lˣ` is the embedded determinant norm,
  `∏_{i<d} θ^i(c) = N_{L/F}(c)`, by `IsCyclicAlgebra.prod_powers_eq_algebraMap_norm`.
- `ambientAction_mem_unitCentralizer`: the generator preserves the centralizer `T` of the
  base-changed matrix `γ̃`, because it fixes `γ̃` (`ambientAction_baseChange`).

`nonempty_twistedRepresentatives` applies the abstract count with the following data:

- `T` is the commutative centralizer of `γ̃` (`unitCentralizerCommGroup`, using
  `regular_baseChange`);
- `θ` is the generator restricted to `T` (`restrictAut`), and `ι` is `centralizerAdjoint`;
- `L` is the unit group of the cyclic algebra, with `g` induced by the generator;
- `λ` is the scalar embedding.

The finiteness hypotheses come from `powerClassFinite_unitCentralizer` and
`PowerClassFinite.finiteAlgebra`, the latter using that the cyclic algebra is finite and
reduced over `F`. The parameters are those of `exists_twistedClassParameter`. Their `b` have
ordered norm `γ̃` (`orderedNorm_eq_prod`, `orderedNorm_hom`). Their `c` have norm `μ(γ)`.
Equal codes give an `IsEquivalentTwistedParameter`, hence twisted conjugacy by
`isTwistedConjugate_iff_isEquivalentTwistedParameter`. `nonempty_representatives_of_codes`
then gives the representatives.

The finiteness of the twisted classes in a stable norm class follows Labesse, Astérisque 257
(1999), §2.5.
