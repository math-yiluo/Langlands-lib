# The Poincaré tensors of the actual duals over an Artinian base

Let \(R\) be a local Artinian \(\mathbb Q\)-algebra.

- `finiteAffineCover X`: a finite affine open cover of a quasi-compact scheme.
  It is a finite affine refinement of `Scheme.affineOpenCover`
  (`exists_trivializingRefinement` with no line bundles).
- `artinianPoincareDual P`: for every abelian scheme \(A\) over \(R\), the dual
  witness `DualWitness.ofQuasiSeparated A` (from the Library's existence and
  geometry of relative duals over quasi-separated bases) together with a finite
  affine cover of its dual.
- `poincareTensorOf dual`: for any family of chosen duals and every finite
  affine cover \(U\) of \(A\), the unique tensor
  \(t_{A,U}\in H^1(A)_U\otimes H^1(A^\vee)\) whose cross cup product refines to
  the first Chern class of the Poincaré bundle (`exists_poincareTensor`;
  `poincareTensorOf_spec`).
- `hom0_inductionOn`: induction on rational homomorphisms
  \(\mathbb Q\otimes_{\mathbb Z}\mathrm{Hom}\).

Let \(I\subset R\) be an ideal with \(I^2=0\). Maps are composed from right
to left. For an abelian scheme \(A\) over \(R\) with reduction \(A_0\) and a
dual witness \(W\) of \(A_0\), let \(g\colon (A^\vee)_0\cong W^\vee\) be the
comparison from the reduction of the chosen thicker dual to the dual of the
reduction (`quotientIso`).

- `poincareTensorOf_markingCompatible`: the property `MarkingCompatible`. For a
  reduced isomorphism \(e\colon A'_0\cong A_0\) and the transported dual marking
  \(d\) (`quotientDualMarking`), \((e^*\otimes d^*)(t_{A,U})=t_{A',U'}\). This
  follows from `tensorMap_deRhamPullbackH1_eq_of_firstChern` applied to the
  reduced product map \(e\times d\). The line bundle isomorphism is
  `nonempty_marking_poincare_iso`, whose hypothesis is
  `quotientDualMarking_comp`.
- `poincareTensorOf_dualEndomorphism_integral` and
  `poincareTensorOf_dualEndomorphismCompatible`: the property
  `DualEndomorphismCompatible`. For an endomorphism \(f\) of \(A_0\),
  \((f^*\otimes 1)(t)=(1\otimes b^*)(t)\) with \(b=g^{-1}\circ f^\vee\circ g\),
  where \(f^\vee\colon W^\vee\to W^\vee\) is the dual endomorphism.
  This is the two-morphism comparison
  `tensorMap_deRhamPullbackH1_eq_of_pullbackIso` with
  `nonempty_dualEndomorphism_poincare_iso`. Rational endomorphisms follow by
  additivity and rational scaling: `quotientDualEndomorphismLinear`,
  `dualEndomorphismHom0_tmul`, `quotientDualEndomorphism_tmul`.
- `poincareTensorOf_polarizationSwap`: the property `PolarizationSwap`. For a
  reduced polarization \(\lambda\colon A_0\to W^\vee\) and
  \(L=(g^{-1}\circ\lambda)^*\), put
  \(\tau=(1\otimes L)(t)\). Then interchanging the factors negates \(\tau\).
  With \(\mu=2(g^{-1}\circ\lambda)\colon A_0\to(A^\vee)_0\), so that
  \(g\circ\mu=2\lambda\), the swapped comparison
  `tensorMap_deRhamPullbackH1_eq_neg_comm_of_pullbackIso` with
  `nonempty_swap_poincare_iso` gives \(2\tau=-\mathrm{comm}(2\tau)\), by
  additivity of corrected pullback (`deRhamPullbackH1_add`). Since \(2\) is a
  unit in \(R\), \(\mathrm{comm}(\tau)=-\tau\).
