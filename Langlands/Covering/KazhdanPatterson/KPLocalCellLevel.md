# Small open subgroups with a cell factorization in a cover of `GL_r` over an ultrametric field

The module `Langlands.Covering.KazhdanPatterson.KPLocalCellLevel` shows that a topological cover
of `GL_r(F)`, `F` a complete ultrametric field, has arbitrarily small open subgroups `K'`
contained in the set of cell products `(H ∩ K') ũ(N) (w⁻¹ ũ(N) w ∩ K')` of `KPLocalCellVectors`.
They play the role of the small open compact subgroup `L` in the proof of Lemma I.3.1 of Kazhdan
and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), printed p. 75), which takes a
function supported on `B̃_* η L w₀`; they are used at the finite places. All declarations are in the namespace
`Langlands.KazhdanPatterson`.

## Lifting subgroups through a local homeomorphism

- `exists_lift_nhds` (theorem): let `q : E →* G` be a homomorphism of topological groups which is
  a local homeomorphism. Every neighbourhood `W` of the identity of `E` contains an open
  neighbourhood `V` of the identity such that `q '' V` is open, `q` is injective on `V`, and for
  every subgroup `Γ` of `G` contained in `q '' V` the set `V ∩ q⁻¹(Γ)` is a subgroup of `E`.

## Cell factorizations

Let `F` be a complete nontrivially normed field with `‖x + y‖ ≤ max ‖x‖ ‖y‖`, `E` a topological
group and `q : E →* GL_r(F)` a local homeomorphism whose kernel is central and killed by an
integer `n` that is nonzero in `F`.

- `exists_isKPCellFactorization` (theorem): let `ũ` be a homomorphic lift of the upper
  unitriangular group `N(F)` through `q`, `H` a subgroup of `E` containing every element over the
  diagonal matrix of some `d^n` and normalizing `ũ(N(F))`, and `w ∈ E` with
  `q(w) l q(w)⁻¹` upper unitriangular for every lower unitriangular `l`. Then every neighbourhood
  of the identity of `E` contains an open subgroup `K'` with
  `IsKPCellFactorization H ũ(N(F)) (w⁻¹ ũ(N(F)) w) K'`: every element of `K'` is `h u l` with
  `h ∈ H ∩ K'`, `u ∈ ũ(N(F))` and `l ∈ w⁻¹ ũ(N(F)) w ∩ K'`.

  The subgroup is `V ∩ q⁻¹(Γ)` as in `exists_lift_nhds`, for a congruence subgroup
  `Γ = ultrametricLevel` of `KPUltrametricLevel` contained in `q '' V` and small enough that its
  diagonal elements are `n`-th powers (`exists_eq_diagonalMatrixUnits_pow`) and that the lifts of
  its unipotent elements stay in `V`. An element `k` of `K'` has image `n t l` by the Iwahori
  factorization `ultrametricLevel_factor`. The lift `ũ` is continuous
  (`Covering.GenuineAutomorphic.continuous_lift_of_isLocalHomeomorph`), so the lifts of the
  unipotent factors, `ũ(n)` and `w⁻¹ ũ(q(w) l q(w)⁻¹) w`, lie in `V` and hence in `K'`; the remaining
  factor `τ` of `k = ũ(n) τ (w⁻¹ ũ(q(w) l q(w)⁻¹) w)` lies in `K'` over the diagonal matrix `t`, which is
  an `n`-th power, so `τ ∈ H`, and `k = τ (τ⁻¹ ũ(n) τ) (w⁻¹ ũ(q(w) l q(w)⁻¹) w)`.
