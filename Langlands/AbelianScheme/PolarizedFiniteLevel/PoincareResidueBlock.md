# The tangent evaluation of the Poincaré cross tensor on the residue fibre

The setting is that of `PoincareResidueTangent`: \(R\) is an Artinian local
\(\mathbb Q\)-algebra, \(I\) is a maximal ideal and \(k=R/I\). \(A\) is an
abelian scheme with dual \(B\) and Poincaré bundle \(\mathcal P\), \(A_k\) is
its reduction, and \(U\), \(V\) are finite affine covers of \(A\) and \(B\).

- `originChart`: a chart of \(V\) containing the image of the origin of the dual
  of \(A_k\). Every residue tangent point lies in it
  (`residueTangentPoint_originChart`).
- `exists_residueCover_crossResidue_eq`: let
  \(t\in H^1(A,U)\otimes H^1(B,V)\) have cross cup product (`crossCupH1`) that
  refines to the first Chern class of \(\mathcal P\) (`RefinesToFirstChern`).
  Suppose \(t=(\iota_A\otimes1)(u)+(1\otimes\iota_B)(v)\) with closed-form
  classes \(\iota\) (`closedFormClass`). Then there is a finite affine cover
  \(U'\) of \(A_k\), with a chart map \(\gamma\) into the scalar extension of
  \(U\), such that for every tangent vector \(\tau\) of the dual of \(A_k\) at the
  origin
  \[
  \operatorname{crossResidue}_{c_\tau}\bigl((\pi_A\otimes1)(v)\bigr)
  =\Phi_{U'}(\tau).
  \]
  Here \(\pi_A\) is `toStructureH1`, \(c_\tau\) is `residueTangentPoint`, and
  \(\Phi_{U'}\) is `dualTangentStructureH1Equiv`.

## Proof

Write \(V_1\) for the trivializing refinement of the product cover given by
`RefinesToFirstChern`, with chart map \(\rho\).

1. The cover \(U'\) comes from `exists_adaptedRefinement`, applied to an affine
   cover of \(A_k\), the τ-independent map `residueBaseMap` and \(V_1\). Its
   charts are nonempty and map into charts of \(V_1\). Since \(a_\tau\) is the
   projection followed by `residueBaseMap` on points, the same chart map works
   for \(a_\tau\) for every \(\tau\).
2. Represent the cross cup of \(t\) by the sum of the cocycles of
   `exists_positiveCocycle_crossCup_closedForm` (for \(v\)) and
   `exists_positiveCocycle_crossCup_closedForm_fst` (for \(u\)). Both have zero
   function part. The charts of \(U'\) are nonempty and their points map to the
   origin, so the residue tangent point lies in the needed second-factor
   charts.
3. The scalar tangent class of the sum is the cross residue of
   \((\pi_A\otimes1)(v)\) plus zero.
4. By `scalarTangentOverlapClass_of_refinesToFirstChern`, this class is the class
   of the normalized transitions of \(a_\tau^*\mathcal P\). That class is
   \(\Phi_{U'}(\tau)\) by `residueTangentFrameCocycle_class`.
