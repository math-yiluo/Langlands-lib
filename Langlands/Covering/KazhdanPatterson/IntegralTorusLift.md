# Lifting a diagonal subgroup on which the coroot defects vanish

**Setting.** \(q\colon W\to\mathrm{SL}_{r+1}(F)\) is a surjective homomorphism whose kernel is
central and killed by a natural number \(e\) with \(e\neq0\) in \(F\). For a root \((i,j)\) let
\(h_{ij}(x)\) be the Library's canonical coroot lift `rootCorootPowerLift`, built from the
canonical root lifts, and \(d_{ij}(x,y)=h_{ij}(x)h_{ij}(y)h_{ij}(xy)^{-1}\) its defect
`rootCorootPowerDefect`, an element of the kernel of \(q\).

`HasTrivialCorootDefectsOn V` says that \(d_{ij}(x,y)=1\) for every root and all \(x,y\) in a
subgroup \(V\subseteq F^\times\). Assume it in the rest of this page.

- `integralCorootHom` is \(h_{ij}\) restricted to \(V\); the hypothesis makes it a group
  homomorphism \(V\to W\).
- `commute_integralCorootHom`: these homomorphisms commute with each other. The element
  \(g=h_{ij}(x)\) projects to a diagonal matrix with entries in \(V\), so by the Library lemma
  `monomial_conj_rootCorootPowerLift` conjugation by \(g\) sends \(h_{ab}(y)\) to
  \(h_{ab}(dy)h_{ab}(d)^{-1}\) for some \(d\in V\), and this equals \(h_{ab}(y)\) because the
  defect \(d_{ab}(y,d)\) vanishes.
- `integralTorusLift` is the product over the simple roots of these commuting homomorphisms,
  a homomorphism \((V)^r\to W\) (Mathlib's `MonoidHom.noncommPiCoprod`).
  `integralTorusLift_projects` and `toGL_integralTorusLift`: it lifts the determinant-one
  diagonal matrix with simple coroot coordinates \(x\) (`slDiagonalCorootEquiv`), whose diagonal
  entries lie in \(V\) (`simpleCorootCoordinates_symm_apply_mem`).
- `integralTorusLift_conj_transvectionPowerLift`: conjugation by a lifted torus element
  rescales the canonical root lifts as the diagonal matrix rescales the root elements
  (the Library lemma `conj_transvectionPowerLift`).

The modules `LiftedIwahori` and `PrincipalIwahoriLift` use this lift for the diagonal part of
an Iwahori subgroup, with \(V\) a group of integral units.
