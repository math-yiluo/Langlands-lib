# Hopf algebra structures detected on an exhausting family of Hopf algebras

The module `Langlands.RingTheory.HopfAlgebra.Exhaustion` builds a Hopf algebra structure on a
commutative algebra \(B\) from linear maps \(\Delta\), \(\varepsilon\), \(S\) on \(B\) that are
compatible with a family of algebra homomorphisms from Hopf algebras whose ranges exhaust
\(B\). It is a general tool; the motivating example is an algebra of locally constant functions
on a profinite group, which is the union of the algebras of functions on its finite quotients
(see `Langlands.RingTheory.Coalgebra.ProfiniteDoubleTwist`). All declarations are in the
namespace `Langlands.RingTheory.HopfAlgebra`.

## Conventions

\(R\) is a commutative ring and \(B\) a commutative \(R\)-algebra
(`[CommRing B] [Algebra R B]`). `A : ι → Type w` is a family of commutative \(R\)-Hopf algebras
(`[∀ j, CommRing (A j)] [∀ j, HopfAlgebra R (A j)]`) and `i : ∀ j, A j →ₐ[R] B` a family of
\(R\)-algebra homomorphisms. `comul : B →ₗ[R] B ⊗[R] B`, `counit : B →ₗ[R] R` and
`antipode : B →ₗ[R] B` are \(R\)-linear maps, written \(\Delta\), \(\varepsilon\), \(S\).

## Declarations

- `IsHopfExhaustion A i comul counit antipode` is a structure (a proposition) with the fields
  - `comul_comp`: \(\Delta \circ i_j = (i_j \otimes i_j) \circ \Delta_{A_j}\) for every \(j\);
  - `counit_comp`: \(\varepsilon \circ i_j = \varepsilon_{A_j}\);
  - `antipode_comp`: \(S \circ i_j = i_j \circ S_{A_j}\);
  - `exists_mem_range`: for all \(b_1, b_2 \in B\) there are \(j\) and
    \(a_1, a_2 \in A_j\) with \(i_j(a_1) = b_1\) and \(i_j(a_2) = b_2\).
- For `h : IsHopfExhaustion A i comul counit antipode`: `h.comul_apply`, `h.counit_apply` and
  `h.antipode_apply` are the three compatibilities applied to an element; `h.exists_eq`: every
  element of \(B\) lies in the range of some \(i_j\). The lemmas `h.assoc_rTensor_map`,
  `h.lTensor_map`, `h.rTensor_counit_map`, `h.lTensor_counit_map`, `h.mul_rTensor_antipode_map`
  and `h.mul_lTensor_antipode_map` transport the maps occurring in the coalgebra and antipode
  axioms (\(\mathrm{assoc} \circ (\Delta \otimes \mathrm{id})\), \(\mathrm{id} \otimes \Delta\),
  \(\varepsilon \otimes \mathrm{id}\), \(\mathrm{id} \otimes \varepsilon\),
  \(m \circ (S \otimes \mathrm{id})\), \(m \circ (\mathrm{id} \otimes S)\)) from
  \(A_j \otimes A_j\) to \(B \otimes B\) along \(i_j \otimes i_j\).
- `coalgebraOfExhaustion h : Coalgebra R B`, `bialgebraOfExhaustion h : Bialgebra R B` and
  `hopfAlgebraOfExhaustion h : HopfAlgebra R B` are the structures with comultiplication
  `comul`, counit `counit` and antipode `antipode`. They are abbreviations (definitions, not
  instances). `hopfAlgebraOfExhaustion_comul`, `hopfAlgebraOfExhaustion_counit` and
  `hopfAlgebraOfExhaustion_antipode` state that the maps of `hopfAlgebraOfExhaustion h` are
  `comul`, `counit` and `antipode` (by `rfl`).

## Proofs

Each axiom is an identity between maps out of \(B\), or for multiplicativity out of pairs of
elements of \(B\). Given an element \(b\), write \(b = i_j(a)\) (`exists_eq`); given two
elements, write them in the range of a common \(i_j\) (`exists_mem_range`). The compatibility
lemmas move both sides of the identity to the image under \(i_j\), \(i_j \otimes i_j\) or
\(i_j \otimes (i_j \otimes i_j)\) of the corresponding sides in \(A_j\), where the axiom holds.

- Coassociativity and the counit laws: by `assoc_rTensor_map`, `lTensor_map`,
  `rTensor_counit_map` and `lTensor_counit_map` (each proved by induction on tensors) and the
  axioms of `Coalgebra` in \(A_j\).
- The bialgebra axioms (through `Bialgebra.mk'`): \(\varepsilon(1) = 1\) and \(\Delta(1) = 1\)
  from \(1 = i_j(1)\); multiplicativity of \(\varepsilon\) and \(\Delta\) from writing
  \(b_1 b_2 = i_j(a_1 a_2)\) and using that \(i_j \otimes i_j\) is an algebra homomorphism
  (`Algebra.TensorProduct.map`).
- The antipode identities: by `mul_rTensor_antipode_map` and `mul_lTensor_antipode_map`, the
  antipode identities of \(A_j\) and `AlgHom.commutes`.

## Relation to the literature

The statement and its proof are elementary and are not taken from a particular source. The
situation it abstracts is a Hopf algebra given as a direct limit of Hopf algebras, such as
Weissman's \(\mathcal{O}(\Gamma_F) = \varinjlim \mathcal{O}(\operatorname{Gal}(L/F))\), the
direct limit of the rings of functions on the finite quotients \(\operatorname{Gal}(L/F)\) of
the absolute Galois group (M. H. Weissman, *Split metaplectic groups and their L-groups*, J.
reine angew. Math. 696 (2014), 89–141, §3.1.2, p. 103). The module does not use directedness:
it only needs any two elements to lie in the range of one member of the family, and the maps
\(i_j\) need not be injective.
