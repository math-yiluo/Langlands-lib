# Consequences of the type A Steinberg relations

The module `Langlands.Covering.KazhdanPatterson.TypeASteinbergFamily` works with an arbitrary
family `y` of elements `y_α(t)` of a group `G`, indexed by the roots `α` of
`typeASteinbergData r` (ordered pairs of distinct positions in `Fin (r + 1)`) and by `t ∈ F`.
When `y` satisfies `SatisfiesSteinbergRelations` and `r ≠ 1`, so that the relations are root
additivity (A) and the commutator relations (B), it derives the standard consequences.

* `x y i j t` extends the family to all pairs of positions, with value `1` on the diagonal;
  `weyl y i j a = x_{ij}(a) x_{ji}(-a⁻¹) x_{ij}(a)`, `tor y i j a = weyl y i j a · weyl y i j (-1)`
  and `defect y i j a b = h_{ij}(a) h_{ij}(b) h_{ij}(ab)⁻¹` are the Weyl elements, the torus
  elements and the torus defects. They agree with the words `weylWord`, `torusWord` and
  `torusDefectWord` of the presentation (`weyl_of_ne`, `tor_of_ne`, `defect_of_ne`) and are
  preserved by group homomorphisms (`map_x`, `map_weyl`, `map_tor`, `map_defect`).
* `x_add`, `x_zero`, `x_neg`, `x_commutator` (`⁅x_{ij}(t), x_{jk}(u)⁆ = x_{ik}(tu)` for distinct
  `i, j, k`) and `x_commute` (root elements whose pairs do not concatenate commute).
* Conjugation of root elements by Weyl elements (`conj_weyl_left`, `conj_weyl_right`, their
  primed variants, `conj_weyl_disjoint`, `conj_weyl_self`) and by torus elements (`conj_tor_x`:
  `h_{ij}(a)` scales `x_{kl}(u)` by `a` to the pairing of the coroot of `(i, j)` with `(k, l)`).
* The rank-one relation `weyl_rankOne`: `w_{ij}(a) x_{ij}(u) w_{ij}(-a) = x_{ji}(-a⁻² u)`.
* Conjugation of torus elements and defects (`conj_defect_x`, `conj_tor_weyl`, `conj_tor_tor`) and
  `commutator_tor_tor`: for distinct `i, j, k`,
  `⁅h_{ij}(u), h_{ik}(v)⁆ = (h_{ik}(v) h_{ik}(u) h_{ik}(vu)⁻¹)⁻¹`, the identity behind the
  bimultiplicativity of the defects.
* General group lemmas on commutators with central factors (`commutator_mul_right_of_mem_center`,
  `commutator_mul_left_of_mem_center`, `commutator_mem_center_mul_right`,
  `commutator_mem_center_mul_left`, `conj_eq_of_mem_center`).

These are the type A cases of R. Steinberg, *Lectures on Chevalley Groups* (2016), Chapter 6,
Lemma 37, printed p. 44 (PDF p. 57) (source ID `steinberg-2016-lectures-chevalley-groups`,
SHA-256 `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`), and of J. Milnor,
*Introduction to Algebraic K-Theory* (1971), §9, Lemma 9.2 and Corollary 9.4, printed p. 72
(PDF p. 76), and Lemma 9.6, printed p. 73 (PDF p. 77) (source ID `milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`). They apply both to the
Steinberg group itself and to every group receiving a homomorphism from it.
