# Specialization of nonzero solutions of Laurent families

The module `Langlands.LinearAlgebra.LaurentFamilySpecialization` (namespace
`Langlands.LaurentFamily`) proves an elementary specialization principle. A family of
linear equations whose coefficients are Laurent polynomials in a parameter has a nonzero
solution at every value of the parameter once it has one at infinitely many values.
The family is evaluated at the values of an injective family of nonzero complex numbers.

## Definition

Fix an index type `ι` and a family `c : ι → ℂˣ`. A family `f : ι → E` of vectors in a
complex vector space is `IsLaurent c f` when there are a finite set `s` of integers and
vectors `w m` with

    f i = ∑_{m ∈ s} (c i)^m • w m      for every i.

So `f` is a single Laurent polynomial with vector coefficients, evaluated at `c i`.

## Closure properties

- `isLaurent_of_eq_sum`: a finite sum `∑_{k ∈ u} (c i)^{e k} • w k` over any finite index
  set is Laurent. Terms with equal exponent are grouped by `Finset.sum_fiberwise_of_maps_to`.
- `isLaurent_const`, `IsLaurent.add`, `IsLaurent.sub`, `IsLaurent.sum`: constants, sums,
  differences and finite sums of Laurent families are Laurent.
- `IsLaurent.map`: the image under a fixed complex-linear map is Laurent.
- `IsLaurent.bilinear`: the image of two Laurent families under a fixed bilinear map is
  Laurent. Exponents add, so the index set is the product of the two index sets.
  `IsLaurent.mul` and `IsLaurent.prod` are the special cases of products of scalars.
- `IsLaurent.pi`: a family of functions on a finite type is Laurent when each coordinate
  is. The function is the sum of its `Pi.single` pieces.

## Vanishing

`IsLaurent.eq_zero_of_infinite`: let `c` be injective and `f : ι → ℂ` Laurent. If
`f i = 0` for infinitely many `i`, then `f` vanishes identically. With `N` the sum of the
absolute values of the exponents, the polynomial `p = ∑ w m X^{m+N}` satisfies
`p(c j) = (c j)^N f j`. It has infinitely many roots `c j`, because `c` is injective, so
`p = 0` by `Polynomial.eq_zero_of_infinite_isRoot`. Since `c i ≠ 0`, `f i = 0`.

## Specialization

`exists_ne_zero_forall_eq_zero`: let `E` be finite-dimensional, `L g i : E → F` linear
maps indexed by an arbitrary type of equations `g`, with each `i ↦ L g i x` Laurent, and
`c` injective. Suppose that for infinitely many `i` some nonzero `x` satisfies
`L g i x = 0` for all `g`. Then this holds for every `i`.

The proof argues by contradiction at an index `i` where only `x = 0` solves all equations.

1. A finite set `t` of equations minimizing the dimension of
   `S t = ⋂_{g ∈ t} ker (L g i)` is chosen with `Function.argmin`. Adding any equation
   does not lower the dimension, so `S t` lies in every kernel, and `S t = 0`.
2. The finite system `M j = (L g j)_{g ∈ t}` is therefore injective at `i`. A left
   inverse `R` gives endomorphisms `N j = R ∘ M j` of `E` with `N i = id`.
3. The matrix entries of `N j` in a basis are Laurent, so the determinant `d j` is
   Laurent: a sum over permutations of signed products. Since `d i = 1`,
   `IsLaurent.eq_zero_of_infinite` shows that `d j = 0` for only finitely many `j`.
4. At every other `j`, `N j` is invertible, so a common solution of the equations at `j`
   is zero. Hence only finitely many indices have a nonzero solution, contradicting the
   hypothesis.

`exists_ne_zero_commuting` is the form used for intertwiners. Let `A g i` and `B g i` be
operators on finite-dimensional spaces `V` and `W`, Laurent in an injective `c`. If for
infinitely many `i` some nonzero linear map `T : V → W` satisfies
`T ∘ A g i = B g i ∘ T` for all `g`, then such a `T` exists for every `i`. The proof
applies `exists_ne_zero_forall_eq_zero` to the linear equations
`T ↦ T ∘ A g i − B g i ∘ T` on the finite-dimensional space `V →ₗ[ℂ] W`. These equations
are Laurent: a linear map is determined by its values on a basis, by `Basis.constr`.

`exists_ne_zero_commuting_of_equiv` allows the spaces to vary with `i`. The operators
`A g i` and `B g i` act on spaces `V i` and `W i`, identified with fixed
finite-dimensional spaces `V` and `W` by linear equivalences `eV i` and `eW i`. The
hypothesis is that the transported operators `eV i ∘ A g i ∘ (eV i)⁻¹` and
`eW i ∘ B g i ∘ (eW i)⁻¹` are Laurent. Conjugating by these equivalences is a bijection
`T ↦ eW i ∘ T ∘ (eV i)⁻¹` between intertwiners that preserves being nonzero, so the
statement reduces to `exists_ne_zero_commuting`.

## Origin

This is the standard fact that a linear system whose coefficients are Laurent polynomials
in one variable, and which has nonzero solutions at infinitely many values of the
variable, has a nonzero solution at every nonzero value. Over the field of rational
functions, a nonzero solution exists unless some maximal minor of a finite subsystem is
a nonzero Laurent polynomial, and such a polynomial has only finitely many zeros. It is
the linear-algebra step of the specialization argument sketched in the Markdown of
`Langlands.Covering.KazhdanPatterson.KPOppositeFamilyInputStatements` for
`KPOppositeHeckeSpecializationStatement`. That argument is an internal replacement for the
use of characters in J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem
for reductive p-adic groups*, J. Analyse Math. 47 (1986), Lemma 5.4(iii). The proof above
uses a minimal finite subsystem and one determinant in place of minors over the field of
rational functions.
