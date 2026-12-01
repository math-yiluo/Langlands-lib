# Poincaré bundles on reductions under reduced markings and dual endomorphisms

Let \(R\) be a commutative ring and \(I\subset R\) an ideal. For an abelian
scheme \(A\) over \(R\) with a dual witness \(D\),
`DualWitness.poincare P D` is the Poincaré line bundle on
\(A\times_R A^\vee\) (`poincareOnProduct`). For a dual witness \(W\) of the
reduction \(A_0\), the canonical comparison
\(g\colon (A^\vee)_0\cong W^\vee\) is `D.baseChangeIso P (quotientBaseMap I) W`.
Its underlying scheme map is the base-change comparison of dual schemes
(`hom_baseChangeIso_hom`, from `dualAbelianBaseChangeIso_hom`).

- `nonempty_poincare_reductionMap`: let a point \(m\) of \(A\times_R A^\vee\)
  have components that are reductions of points \(x\) of \(A_0\) and \(y\) of
  \((A^\vee)_0\). Then the pullback of the Poincaré bundle along \(m\) is the
  Poincaré bundle of \(A_0\) at \((x, g(y))\). It combines
  `poincareOnProductPullbackIso` and `nonempty_poincarePoint_reduction`.
- `nonempty_marking_poincare_iso`: let \(A'\) be a second abelian scheme over
  \(R\) with dual witness \(D'\), let \(W'\) be a dual witness of its reduction
  \(A'_0\), and let \(g'\colon (A'^\vee)_0\cong W'^\vee\) be the analogous
  base-change comparison `D'.baseChangeIso P (quotientBaseMap I) W'`. Let
  \(e\colon A'_0\to A_0\) be a homomorphism of reductions and
  \(d\colon (A'^\vee)_0\to(A^\vee)_0\) one of the reduced duals, with
  \(e^\vee\circ g\circ d = g'\), where \(e^\vee\colon W^\vee\to W'^\vee\) is the
  dual map `W'.map P W e`. Then the reduction of the Poincaré bundle of \(A'\) is
  isomorphic to the pullback of the Poincaré bundle of \(A\) along the reduced
  product map \(e\times d\) (`productReductionMap`). Both sides become Poincaré
  bundles of reductions at points. The functoriality
  `nonempty_poincarePoint_dualSchemeMap` for \(e\) and the relation on \(d\)
  identify them.
- `nonempty_dualEndomorphism_poincare_iso`: for an endomorphism \(f\) of
  \(A_0\) and an endomorphism \(b\) of \((A^\vee)_0\) with
  \(g\circ b = f^\vee\circ g\), where \(f^\vee\colon W^\vee\to W^\vee\) is the
  dual map `W.map P W f`, the pullbacks of the Poincaré bundle of \(A\)
  along \(f\times 1\) and \(1\times b\) are isomorphic.

## Polarizations

Let \(S\) be quasi-separated, \(A_0\) an abelian scheme over \(S\) with dual
witness \(W\), and \(\lambda\colon A_0\to A_0^\vee\) a polarization
(`DualWitness.IsPolarization`). `twoDualMap P W λ` is the scheme map of
\(2\lambda\) into the dual parameter scheme.

- `poincareSliceSymmetric_two_smul`: \(2\lambda\) has symmetric Poincaré slices
  at every point. By the Library's `polarizationDiagonalMumford`
  (Mumford–Fogarty–Kirwan, GIT, Prop. 6.10), \(2\lambda\) is the Mumford map of
  the diagonal Poincaré pullback \((1,\lambda)^*\mathcal P\). Mumford maps have
  symmetric slices (`poincareSliceSymmetric_mumfordSchemeMap`).
- `nonempty_poincarePoint_two_smul_swap`: for points \(x,y\) of \(A_0\) over the
  same point of \(S\), the Poincaré bundle at \((x, 2\lambda(y))\) is isomorphic
  to the one at \((y, 2\lambda(x))\). This is the slice symmetry at the identity
  point, pulled back along \((y,x)\).
- `nonempty_swap_poincare_iso`: for a reduced homomorphism
  \(\mu\colon A_0\to(A^\vee)_0\) with \(g\circ\mu=2\lambda\), the pullbacks of
  the Poincaré bundle of \(A\) along the reduced maps \(1\times\mu\) and
  \((x,y)\mapsto(y,\mu(x))\) (`swappedProductReductionMap`) are isomorphic.
