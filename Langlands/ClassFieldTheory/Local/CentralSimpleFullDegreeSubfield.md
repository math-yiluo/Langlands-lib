# Subfields of full degree in central simple algebras over local fields

A central simple algebra of dimension `d²` over a nonarchimedean local field `K`
contains a field extension of `K` of degree `d`. This is the local case of the
classical fact that a central simple algebra of degree `d` contains a maximal
commutative subfield of degree `d`. The module proves it from results already in the
Library on local division algebras and unramified extensions.

## Definition

- `HasSubfieldOfDegree K B d`: for a field `K` and a `K`-algebra `B` (both in the
  same universe), there are a field `T`, finite-dimensional of dimension `d` over
  `K`, and an injective `K`-algebra homomorphism `T →ₐ[K] B`. Injectivity is part of
  the definition, so `B` contains a copy of `T`; without it the zero algebra would
  satisfy the condition.

## Statements

- `isCentral_of_isCentral_matrix`: for a field `K`, a division ring `D` that is a
  `K`-algebra and `r ≠ 0`, if `Matrix (Fin r) (Fin r) D` is central over `K`, then so
  is `D`. A central element `z` of `D` gives the scalar matrix of `z`, which is
  central in the matrix algebra (Mathlib's
  `Matrix.subalgebraCenter_eq_scalarAlgHom_map`). It is therefore `algebraMap K _ k`
  for some `k`, and comparing the `(0, 0)` entries gives `z = algebraMap K D k`.
- `hasSubfieldOfDegree_of_finrank`: let `K` be a nonarchimedean local field and `B`
  a finite-dimensional, central and simple `K`-algebra with `finrank K B = d * d`.
  Then `HasSubfieldOfDegree K B d`.
- `exists_common_field_algHom_of_finrank`: under the same hypotheses there is a
  field `T` with `finrank K T = d` together with `K`-algebra homomorphisms
  `T →ₐ[K] Matrix (Fin d) (Fin d) K` and `T →ₐ[K] B`. The first is the regular
  representation `Algebra.leftMulMatrix` in a basis of `T` over `K` indexed by
  `Fin d`; the second is the injective homomorphism from
  `hasSubfieldOfDegree_of_finrank`. The statement records only the existence of the two
  homomorphisms; both codomains are nontrivial, so they are injective.

## Proof of `hasSubfieldOfDegree_of_finrank`

1. `B` is Artinian since it is finite-dimensional, so Mathlib's Wedderburn–Artin
   theorem `IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite` gives `r ≠ 0`, a
   finite-dimensional division `K`-algebra `D` and `eB : B ≃ₐ[K] M_r(D)`. The matrix
   algebra is central, being isomorphic to `B`, so `D` is central by
   `isCentral_of_isCentral_matrix`.
2. Write `s` for `Langlands.CentralSimple.reducedDegree K D`. By
   `Langlands.CentralSimple.finrank_eq_reducedDegree_mul_self`,
   `finrank K D = s * s`. Then `finrank K B = (r * s) * (r * s)`, so `d = r * s`.
3. `Langlands.CentralDivision.exists_localDivision_splittingDegree` gives a field `E`
   with `finrank K E = s` over which the Brauer class of `D` vanishes. Through
   `Langlands.Brauer.scalarExtension_classOf` and `Langlands.Brauer.classOf_eq_zero_iff`
   the algebra `E ⊗[K] D` is split, and
   `Langlands.CentralDivision.embeddingOfSplitOfReducedDegree` gives a `K`-algebra
   homomorphism `f : E →ₐ[K] D`.
4. `E` is a nonarchimedean local field with the structures of
   `Langlands.LocalField.FiniteExtension`. The field
   `L = Langlands.ClassFieldTheory.Local.finiteUnramifiedFieldOfDegree E r` has
   `finrank E L = r` (`finiteUnramifiedFieldOfDegree_finrank`). Only its degree is used.
5. The regular representation of `L` over `E` in a basis indexed by `Fin r`,
   restricted to `K`, is a `K`-algebra homomorphism `L → M_r(E)`. Composing with
   `f.mapMatrix : M_r(E) → M_r(D)` and `eB.symm` gives `L →ₐ[K] B`.
6. By the tower law `finrank K L = finrank K E * finrank E L = s * r = d`.
7. The composite `L →ₐ[K] B` is injective because `L` is a field and `B` is nontrivial,
   being simple (Mathlib's `RingHom.injective`).

Steps 3–6 follow the standard construction: a degree-`s` splitting field embeds in
the division algebra of degree `s`, and a degree-`r` extension of it embeds in
`M_r` of that field through its regular representation.
