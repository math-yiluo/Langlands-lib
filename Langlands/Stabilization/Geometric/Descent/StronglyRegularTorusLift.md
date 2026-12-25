# Centralizers of torus points and their lifts through central quotients

Module `Langlands.Stabilization.Geometric.Descent.StronglyRegularTorusLift`, namespace
`Langlands.Stabilization.Geometric.Descent`. It collects four facts about centralizers of
rational points. They pass between the full centralizer (`fullCentralizer`, the closed subgroup
representing the centralizer) and the centralizer subgroup functor (`pointCentralizer`), across
base change and through central quotients.

## Results

- `pointCentralizer_le_range_of_isTorus`: let `Q` be connected reductive over a field `k` with
  maximal torus `i : T → Q`, and let `t ∈ T(k)`. If the full centralizer of `i(t)` is a torus,
  then `Q.pointCentralizer (i(t)) ≤ SubgroupFunctor.range i`.

  Proof: the full centralizer `C` is commutative, so each of its points commutes with all points
  of `C`. Points of `T` commute with `i(t)` and so lie in `C`. Hence every point of `C`
  centralizes `T`. The centralizer of the maximal torus is `T` (`maximalTorusCentralizer`).
- `baseChangeSectionHom_eq_symm`: the base change of a section `x` along `b : S' → S` is the
  inverse of `baseChangeBasePointsEquiv b G` applied to the pullback `toUnit ≫ x`. This holds
  by unfolding `baseChangeSectionHom` and the uniqueness of maps to the terminal object.
- `mem_range_baseChange_of_commute`: if `G.pointCentralizer x ≤ SubgroupFunctor.range j`, then a
  point over `S'` commuting with the base change of `x` lies in the range of the base change of
  `j`. The centralizer functor commutes with base change (`pointCentralizer_baseChange`),
  `SubgroupFunctor.baseChange_mono` preserves the containment, and the range of a base-changed
  homomorphism is the base change of the range (`SubgroupFunctor.range_baseChangeHom`).
- `isTorus_fullCentralizer_of_centralQuotient` (`k` of characteristic zero): let
  `q : C → D` be a central quotient by an induced torus (`CentralQuotient i q`) and
  `ψ : D ≅ G'` an isomorphism. Suppose the centralizer in `G'` of the image of `y ∈ C(k)` is
  contained in a closed torus `j : T → G'`. Then the full centralizer of `y` in `C` is a torus.

  Proof: let `P` be the preimage of `T` (through `ψ⁻¹`) under `q`
  (`SubgroupPreimage.groupScheme`). It is a torus (`CentralQuotient.preimage_isTorus`) and a
  closed subgroup of `C`. The image under `q` of a point commuting with `y` commutes with
  `q(y)`, so it lies in `T`. Hence the centralizer of `y` is contained in `P`. Since `P` is
  commutative and contains `y`, `range_eq_pointCentralizer` shows that `P` represents the
  centralizer of `y`. The full centralizer is then isomorphic to `P`
  (`IsRepresentedBy.isoOfIsRepresentedBy`), so it is a torus.
