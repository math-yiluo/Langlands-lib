# Subgroups and fpqc quotients of commutative group schemes

Module `Langlands.GroupScheme.CommutativeSubquotients`. Over an arbitrary base
scheme `S`, it proves three elementary facts about commutative group schemes,
i.e. group schemes `G` with `IsCommMonObj G.X`. These are internal helpers
with no literature claim beyond the standard facts they record.

- `Langlands.GroupScheme.CommutativeDecomposition.range_isNormal_of_comm`: for every homomorphism `i : H ⟶ G` into a
  commutative group scheme, the range functor `SubgroupFunctor.range i` is
  normal. On each test scheme the points of `G` form a commutative group, so
  `g * x * g⁻¹ = x`.
- `isCommMonObj_of_mono`: if `i : H ⟶ G` is a homomorphism into a commutative
  group scheme whose underlying morphism over `S` is monic, then `H` is
  commutative. After composing with `i`, the multiplication of `H` precomposed
  with the braiding becomes `(i ⊗ i)` followed by the braiding and the
  multiplication of `G`, by naturality of the braiding. This equals
  `(i ⊗ i) ≫ μ`, and cancellation of the monomorphism `i` concludes.
- `isCommMonObj_of_fpqc`: if `q : G ⟶ Q` is a homomorphism from a commutative
  group scheme whose underlying scheme morphism is quasi-compact, flat and
  surjective, then `Q` is commutative. `FpqcHomDescent.epi_tensorHom` makes
  `q ⊗ q` an epimorphism over `S`. Precomposed with `q ⊗ q`, both sides of
  the commutativity equation become `μ ≫ q` (again by naturality of the
  braiding and commutativity of `G`), and cancellation of the epimorphism
  concludes.
