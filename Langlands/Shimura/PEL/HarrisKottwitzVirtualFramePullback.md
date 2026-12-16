# Pullback of the pairing on the dual isocrystal

Fix a Dieudonné realization with duality and an identification of the tower of a dual abelian variety with the Cartier dual tower. For a rational map $\lambda:B\to B^\vee$, `VirtualDatum.framePairing` evaluates the first functional on the image of the second under `frameOperator`. This extends the operator description of the pairing to a scalar-valued function. It is homogeneous in $\lambda$ for rational scalars by `framePairing_smul`.

Suppose the identifications for $B$ and $X$ come from the Weil characters. For a rational map $f:B\to X$ let $u$ be the pullback from the isocrystal of $X$ to that of $B$. For a rational $\lambda:X\to X^\vee$, `framePairing_pullback` gives
$$
  \langle\varphi,\psi\rangle_{f^\vee\lambda f}
  = \langle\varphi\circ u,\psi\circ u\rangle_{\lambda}.
$$

The proof uses `frameOperator_pullback` from `HarrisKottwitzMarkingWeil`. Its argument starts with an integral map. At each level, naturality of the Weil character identifies the dual map on torsion with precomposition by the original torsion map. Passing to towers and using naturality of Dieudonné duality gives `weilDualLift_natural`. After scaling a rational functional to an integral one, extension of scalars preserves the same identity. Tensor induction extends it to rational morphisms. Composing with the pullback along $\lambda$ and then $u$ gives `frameOperator_pullback`, whose evaluation yields the formula.
