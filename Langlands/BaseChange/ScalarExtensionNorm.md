# Norms from a scalar extension of a cyclic algebra

Let `F` be a characteristic-zero nonarchimedean local field, `P/F` a finite field extension and
`A` a cyclic `F`-algebra (`IsCyclicAlgebra σ l`). This module states, for reuse, the comparison
of norm groups behind the Library's `ellipticNormCriterion` (Arthur–Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, Lemma 1.4,
printed pp. 8–9; Henniart–Lemaire (2011), I.6.12, printed p. 53). The proofs are those of the
corresponding private lemmas of `Langlands.BaseChange.EllipticNormCriterion`.

- `units_normRange_congr`: isomorphic `K`-algebras have the same norm image on units.
- `units_normRange_pi`: a nonempty finite product of copies of a finite `K`-algebra has the same
  norm image on units as one copy. The norm of a tuple is the norm of the product of its
  entries (`Global.AdelicFunctoriality.norm_pi`), and a unit placed in one coordinate with `1`
  elsewhere realizes any norm of one copy.
- `norm_mem_iff_of_tensorField`: let `K/F` be abelian Galois, `L/P` abelian Galois, and
  `q : P ⊗_F K → L` a surjective `P`-algebra map. Then `x ∈ Pˣ` is a norm from `L` exactly when
  `N_{P/F}(x)` is a norm from `K`. The images of `P` and `K` generate `L`, so restriction
  `Gal(L/P) → Gal(K/F)` is injective, and it sends the Artin symbol of `x` to that of
  `N_{P/F}(x)` (`restrictNormalHom_arithmeticFiniteArtin_normUnits`).
- `norm_mem_iff_scalarExtension`: `x ∈ Pˣ` is a norm from `P ⊗_F A` exactly when `N_{P/F}(x)` is
  a norm from `A`. The cyclic coordinates of `A` (`CyclicAlgebraStructure.exists_coordinates`)
  write it as copies of a cyclic field `K`, and those of `P ⊗_F K`
  (`IsCyclicAlgebra.scalarExtension`) as copies of a field `L`. The norm images reduce to one
  copy by `units_normRange_pi`, and `norm_mem_iff_of_tensorField` compares them.
- `norm_mem_iff_scalarExtension_of_finite` allows `P` to live in a separate universe.
  A primitive element realizes `P` as an `AdjoinRoot` in the universe of `F`. The induced
  equivalences on `P` and its tensor product transport both determinant norms.
