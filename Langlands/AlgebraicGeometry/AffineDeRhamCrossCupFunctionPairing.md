# The function pairing on degree-two de Rham classes of a product cover

## Refinement of function cohomology

Let \(X\) be separated over \(\operatorname{Spec}R\), and suppose its relative
differentials have a global finite frame \(E\). Let \(V\) be a finite affine
cover refining a finite affine cover \(U\).

- `quasiIsoAt_functionRefinement`: refinement of Čech complexes of functions
  is a quasi-isomorphism in every degree. The function presheaf is the
  exterior-form presheaf of degree zero (`exteriorFormsZeroIso`), and
  refinement is natural in the presheaf. So the statement is the case \(n=0\)
  of `quasiIsoAt_framedExteriorRefinement`.
- `functionCochain_mem_range_of_refinement`: a degree-two Čech cocycle of
  functions on \(U\) whose refinement to \(V\) is a coboundary is a coboundary.
  This is the injectivity part of `natCochain_quasiIsoAt_iff_cycle_tests` in
  degree two.

## Cocycle facts

- `cechD_cocyclesTwo_fst`: the function part of a degree-two de Rham cocycle is
  a Čech cocycle.
- `cocycle_apply_const`: a degree-one Čech cocycle of functions vanishes on
  constant tuples \((i,i)\). Its coboundary at \((i,i,i)\) is the restriction of
  its value at \((i,i)\), and that restriction is injective.

## The pairing on classes

Let \(P\) be the fibre product of \(X\) and \(Y\) over \(\operatorname{Spec}R\),
with product cover \(W\) of finite affine covers \(U\) and \(V\). Let
\(\varphi\) and \(\psi\) be functionals on degree-one function cochains of
\(U\) and \(V\) that vanish on Čech coboundaries.

- `functionPairingH2`: the functional on the degree-two de Rham module of
  \(W\) given by `crossPairing` on the function part of a representing cocycle.
  It is well defined: a boundary \(D^1(a,\omega)\) has function part
  \(\partial a\), on which the pairing vanishes by `crossPairing_cechD`.
- `functionPairingH2_crossCupH1_tmul`: for degree-one de Rham cocycles \(x\) on
  \(X\) and \(y\) on \(Y\), the pairing of the cross cup product
  \(\mathrm{crossCupH1}([x]\otimes[y])\) is \(\varphi(x_0)\,\psi(y_0)\), where
  \(x_0,y_0\) are the function parts.
- `functionPairingH2_eq_zero_of_refinesToFirstChern`: if the relative
  differentials of \(P\) have a global finite frame and a class refines to the
  first Chern class of a line bundle (`RefinesToFirstChern`), its pairing is
  zero.

## Proofs

For the cross cup, `crossCupH1_tmul` and `cupH1ToH2_class` represent the class
by the cup cochain of the two pulled-back cocycles. By `cochainOne_ofMorphism`,
those cocycles have the function parts of the ordinary pullbacks. The function
part of the cup cochain is then `crossCochain` of \(x_0\) and \(y_0\). By
`cocycle_apply_const`, \(x_0\) vanishes on constant tuples, so
`crossPairing_crossCochain` applies.

For the Chern class, choose a cocycle \(z\) and a refinement on which
\(z\) becomes cohomologous to the first Chern cocycle (`refinementH2_class`,
`mk_eq_mk_iff`). The first Chern cocycle has zero function part
(`firstChernCocycle_fst`). Comparing function parts, the refinement of the
function part of \(z\) is a Čech coboundary
(`refinementTwoCochain_functions`, `moduleCechRefinement_f_apply`). By
`functionCochain_mem_range_of_refinement`, the function part of \(z\) is a
coboundary on \(W\), and `crossPairing_cechD` gives zero.
