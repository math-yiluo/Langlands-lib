# The function block of a cross tensor refining to a first Chern class

## Separation by functionals

`tensor_eq_zero_of_forall_dual`: in a tensor product of two free modules, an
element killed by every pairing \(\varphi\otimes\psi\) of functionals is zero.
Choose bases. The coordinate of the element at a pair of basis indices is its
pairing with the two coordinate functionals
(`Module.Basis.tensorProduct_repr_tmul_apply`).

## Vanishing of the function block

Let \(A\) and \(B\) be abelian schemes over an Artinian local
\(\mathbb{Q}\)-algebra \(R\). Let \(U\) and \(V\) be finite affine covers, let
\(L\) be a line bundle on \(A\times_R B\), and let \(t\) be a tensor of
degree-one de Rham classes. Write \(\kappa(t)\) for its cross cup product on the
product cover.

- `toStructureH1_map_eq_zero_of_inversionCovers`: if both covers are compatible
  with inversion through involutions of their index sets, and \(\kappa(t)\)
  refines to the first Chern class of \(L\), then
  \((\pi_A\otimes\pi_B)(t)=0\). Here \(\pi_A\) and \(\pi_B\) are the
  projections to degree-one function cohomology (`toStructureH1`).
- `toStructureH1_map_eq_zero_of_refinesToFirstChern`: the same conclusion for
  arbitrary finite affine covers.

## Proofs

On inversion-compatible covers, both function cohomology modules are free
(`structureH1_free_artinian`), so it suffices to pair with functionals
\(\varphi\) and \(\psi\). By `exists_functionCochain_dual`, they come from
functionals \(\varphi'\) and \(\psi'\) on degree-one function cochains that
vanish on coboundaries. Pure tensors of classes span, and
`functionPairingH2_crossCupH1_tmul` holds on them. Hence the function pairing
of \(\varphi'\) and \(\psi'\) composed with \(\kappa\) equals
\((\varphi\otimes\psi)\circ(\pi_A\otimes\pi_B)\). The relative differentials of
the product have a global finite frame (`exists_abelianProductFrame`), so
`functionPairingH2_eq_zero_of_refinesToFirstChern` makes the left side vanish
on \(t\).

For arbitrary covers, pass to the inversion covers `inversionCover`. The
original covers refine them, and refinement is bijective on degree-one de Rham
cohomology (`deRhamRefinement_bijective`). So \(t\) is the image of a tensor
\(t_0\) on the inversion covers. Then \(\kappa(t)\) is the refinement of
\(\kappa_0(t_0)\) (`refinementH2_crossCupH1`). Composing refinements
(`refinementH2_comp`) shows that \(\kappa_0(t_0)\) also refines to the first
Chern class of \(L\), so the inversion case applies to \(t_0\). Finally, the
projections to function cohomology commute with refinement up to the
cover-independent identification `structureH1Equiv`
(`deRhamRefinement_structure`). Hence the function block of \(t\) is the image
of that of \(t_0\), which is zero.
