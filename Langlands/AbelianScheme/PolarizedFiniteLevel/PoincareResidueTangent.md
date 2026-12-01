# Tangent vectors of the residue dual as dual-number points of the Poincaré product

Let \(A\) be an abelian scheme over \(R\), with a dual witness \(W_t\) whose dual
is \(B\) (`Wt.dual P`) and whose Poincaré bundle is \(\mathcal P\) on
\(A\times_R B\). Let \(I\) be a maximal ideal and \(k=R/I\). Let
\(A_k=\) `quotientBaseChange I A` be the reduction, with a dual witness \(W'\).
For a tangent vector \(\tau\) at the origin of the dual
\(A_k^\vee=\) `dualScheme A_k` this module defines the following.

- `residueDualMap`: the map \(A_k^\vee\to B\). It is the inverse of the
  base-change comparison of duals (`dualSchemeBaseChangeIso`) followed by the
  reduction map of \(B\).
- `residueTangentPoint`: the dual-number point
  \(c_\tau\colon\operatorname{Spec}k[\varepsilon]\to B\), namely the point of
  \(A_k^\vee\) given by \(\tau\) (`dualTangentNumberPoint`) followed by
  `residueDualMap`. It lies over the base (`residueTangentPoint_hom`).
- `residueTangentProductMap`: the morphism
  \(a_\tau\colon A_k[\varepsilon]\to A\times_R B\). Its first component is the
  projection to \(A_k\) followed by the reduction map to \(A\). Its second
  component is the structure map followed by \(c_\tau\).

## The pulled-back Poincaré bundle

- `residueTangentPoincareIso`: \(a_\tau^*\mathcal P\) is isomorphic to the tangent
  Poincaré bundle of the reduction (`dualTangentPoincareBundle A_k τ`). It is
  assembled from four pieces:
  - the comparison of \(\mathcal P\) with the Poincaré bundle of the reduction
    along reduced points (`nonempty_poincare_reductionMap`);
  - transport of the point along the comparison of duals (`poincarePointCongr`);
  - the identification of the pullback along a composite;
  - `dualTangentPoincarePullbackIso`.
- `residueTangentReductionIso`: the restriction of \(a_\tau^*\mathcal P\) along the
  zero section of the thickening is trivial
  (`dualTangentPoincareReductionIso`).
- `residueTangentFrameCocycle_class`: let \(U'\) be a finite cover of \(A_k\)
  mapping into a cover \(V_1\) of \(A\times_R B\) on which \(\mathcal P\) is
  trivialized. The class of the normalized transitions of \(a_\tau^*\mathcal P\)
  (`tangentFrameCocycle`) in degree-one function cohomology of \(A_k\) is the
  image of \(\tau\) under `dualTangentStructureH1Equiv`. The normalized frames
  give a cocycle bundle isomorphic to \(a_\tau^*\mathcal P\)
  (`normalizedFrameIso`), and `dualTangentStructureH1Equiv_of_cocycle` identifies
  its class.

## Independence of the tangent vector

- `residueBaseMap`: the map \(A_k\to A\times_R B\) whose components are the
  reduction map and the origin of \(A_k^\vee\) followed by `residueDualMap`.
- `closedPoint_residueTangentProductMap`: the zero section of the thickening
  followed by \(a_\tau\) is `residueBaseMap`, for every \(\tau\). The closed point
  of a dual-number point at the origin is the origin
  (`rationalStalkDerivationPoint_closedPoint`).
- `residueTangentProductMap_base_apply`: on underlying points, \(a_\tau\) is the
  projection followed by `residueBaseMap`.
- `residueTangentPoint_mem`: \(c_\tau\) maps \(\operatorname{Spec}k[\varepsilon]\)
  into every open containing the image of the origin.

These facts let one finite cover of \(A_k\), chosen once, serve every tangent
vector at the same time.
