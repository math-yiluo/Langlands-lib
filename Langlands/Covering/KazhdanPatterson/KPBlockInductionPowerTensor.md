# The tensor product of block inductions on the determinant-power subgroups

This module describes the external tensor product of normalized parabolic inductions in several
Kazhdan–Patterson type block covers, restricted to the product of their determinant-power
subgroups. The result is a single smooth induction on that product, from the tuples lying in the
covered parabolics, of the external tensor product of the inducing actions.

Kaplan–Lapid–Zou (*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Proposition 5.1) show that parabolic
induction commutes with the metaplectic tensor product, using the equivalences of categories
attached to special pairs. This module and `KPRefinedInductionPowerPullback` serve a more direct
comparison on the determinant-power subgroups. This module treats the block side.

## A generic congruence for smooth induction

`Induction.smoothInducedCongr h hσ`: if \(P=P'\) are equal subgroups and the inducing actions
\(\sigma\) on \(P\) and \(\sigma'\) on \(P'\) agree along the equality, then
\(\mathrm{Ind}_P\sigma\cong\mathrm{Ind}_{P'}\sigma'\). The isomorphism is the identity after
substituting the equality.

## Setting

Fix a block shape \(B\) of \(r\), a refinement \(S\) of \(B\), \(n\neq0\) in \(F\), block cocycles
\(\kappa_i\), a determinant twist \((H,c)\), local splitting data \(D_i\) of the block covers, and a
faithful coefficient character \(\varepsilon\). Write

- \(G_i\) for the \(i\)-th block cover, of the cocycle `twistedBlockCocycle B κ H c i`;
- \(P_i\) = `(kpParabolicTriple _ (Dᵢ i) hn (S i)).P`, the covered standard parabolic of the shape
  \(S_i\) in \(G_i\);
- \(N_i\) = `powerFactorPreimage B n κ H c i`, the preimage in \(G_i\) of the matrices whose
  determinant is an \(n\)-th power, and \(\hat N=\prod_i N_i\);
- \(\tau_{S,i}\) a genuine smooth representation of the covered Levi of \(S_i\), and
  \(I_i\) = `(kpNormalizedInduction _ (Dᵢ i) hn ε (S i)).obj (τS i)`, its normalized induction to \(G_i\).
  Its inducing action on \(P_i\) is \(\alpha_i\) =
  `(trivialRadicalCharacter _).inducingRepresentation (τS i).obj.representation`.

## Definitions

- `blockPowerParabolic`: the subgroup \(\hat Q=\prod_i(P_i\cap N_i)\) of \(\hat N\), defined as
  `Subgroup.pi` of the preimages of the \(P_i\). `mem_blockPowerParabolic_iff` states that \(y\in\hat Q\)
  exactly when every coordinate \(y_i\) lies in \(P_i\).
- `blockPowerInducing τS`: the representation \(\beta=\boxtimes_i\alpha_i|_{P_i\cap N_i}\) of \(\hat Q\)
  on \(\bigotimes_i\tau_{S,i}\), built with `Induction.productInducing`. `blockPowerInducing_tprod`
  evaluates it on pure tensors: \(\beta(y)(\otimes_i v_i)=\otimes_i\alpha_i(y_i)v_i\).
- `blockPowerProductOpenSubgroup`: \(\prod_i N_i\) as an open subgroup of \(\prod_i G_i\). Each \(N_i\)
  is open (`determinantPowerPreimageOpenSubgroup`), and a finite product of open sets is open.
- `blockPowerProductInclusion`: the identification of \(\hat N\) (functions of \(i\) with values in
  \(N_i\)) with that open subgroup (functions with values in \(G_i\) lying in each \(N_i\)).
  `blockPowerProductInclusion_bijective` and `blockPowerProductInclusion_continuous_isOpenMap` show
  that it is a homeomorphic isomorphism.

## The main equivalence

`blockInductionPowerTensorEquiv hS τS`: if every block has positive size, then
\[
\boxtimes_i\big(I_i|_{N_i}\big)\;\cong\;\mathrm{Ind}_{\hat Q}^{\hat N}\beta
\]
as representations of \(\hat N\). The proof chains five isomorphisms.

1. Each factor \(I_i|_{N_i}\) is by definition \((\mathrm{Ind}_{P_i}^{G_i}\alpha_i)|_{N_i}\), so the
   external tensor product is the restriction of \(\boxtimes_i\mathrm{Ind}_{P_i}^{G_i}\alpha_i\) along
   \(\hat N\to\prod_iG_i\) (`FiniteTensorFiltration.externalCongr`, then the identity map).
2. `Induction.finiteProductTensorMap_bijective`: the canonical map
   \(\bigotimes_i\mathrm{Ind}_{P_i}^{G_i}\alpha_i\to\mathrm{Ind}_{\prod P_i}^{\prod G_i}(\boxtimes_i\alpha_i)\)
   is bijective, because each \(P_i\backslash G_i\) is compact (`kpParabolic_compactSpace`).
3. `Induction.openSubgroupInductionEquiv`: restriction from \(\prod_iG_i\) to the open subgroup
   \(\prod_iN_i\) is smooth induction from \(\prod_iP_i\cap\prod_iN_i\). Every element of
   \(\prod_iG_i\) is a product \(p\,k\) with \(p\in\prod_iP_i\) and \(k\in\prod_iN_i\), coordinatewise by
   `kpParabolic_factor_determinantPower` (this uses positive block sizes).
4. `Induction.smoothQuotientInductionEquiv` transports this along `blockPowerProductInclusion`.
5. `Induction.smoothInducedCongr` identifies the transported parabolic with `blockPowerParabolic`
   and the transported inducing action with `blockPowerInducing`.

## Provenance

The statements are standard properties of smooth induction for products of totally disconnected
groups. Induction commutes with external tensor products when the quotients by the parabolics are
compact. Restriction to an open subgroup \(K\) with \(G=PK\) is Mackey's formula with a single double
coset. They are applied to the block covers of a Kazhdan–Patterson type cover restricted to their
determinant-power subgroups.
