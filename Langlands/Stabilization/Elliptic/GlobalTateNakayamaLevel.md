# Evaluation of idele classes at cocharacters over a splitting field

The module `GlobalTateNakayamaLevel` sets up, for a torus $T$ over a number field $F$
and a finite Galois extension $E\subseteq\bar F$ of $F$ over which $T$ splits, the map
from first cohomology of $\mathrm{Gal}(E/F)$ with coefficients in
$C_E\otimes X_*(T_E)$ to $H^1(F,\,T(\bar F\otimes_F\mathbb A_F)/T(\bar F))$ (the group
`TorusAdeleH1 F T`). This is the evaluation step of the construction of the global
Tate–Nakayama map in Kottwitz, *Stable trace formula: elliptic singular terms* (1986),
§2, (2.1.1); the module itself contains no duality statement.

## Evaluation on idele classes

`evaluate` (in `AdelicTorusEvaluation`) and `adelicEvaluation` (in
`AdelicTorusDuality`) evaluate a cocharacter $x\in X_*(T_E)$ at an idele of $E$, as a unit of
$E\otimes_F\mathbb A_F$, and pass to $T(\bar F\otimes_F\mathbb A_F)$ by extending the first
factor to $\bar F$. The lemmas `tensorUnit_unitEmbedding`, `evaluate_unitEmbedding` and
`adelicEvaluation_unitEmbedding` show that a principal idele $e\in E^\times$ becomes the
unit $e\otimes1$, so its evaluation is a diagonal point, and it is trivial in the
quotient `TorusAdeleQuotient F T`. Hence:

- `classEvaluation F T E x` is the induced homomorphism
  $C_E=\mathbb A_E^\times/E^\times\to T(\bar F\otimes\mathbb A_F)/T(\bar F)$;
- `evalPairing` packages it as a biadditive map on $C_E\times X_*(T_E)$ (additivity in
  $x$ uses that $T$ is split over $E$);
- `evalTensor F T E hs` is the induced additive map on the tensor product
  `tensorRep F T E` $=C_E\otimes X_*(T_E)$, a representation of $\mathrm{Gal}(E/F)$
  (`classRep F E` is the idele class representation, `latRep F T E` the cocharacter
  lattice representation). `evalTensor_tmul` and `evalTensor_tmul_mk` compute it on pure
  tensors.

## Galois equivariance

`resE` is restriction $\mathrm{Gal}(\bar F/F)\to\mathrm{Gal}(E/F)$, and
`resE_isLocallyConstant` records that it is locally constant. The lemmas
`adelicEvaluation_equivariant`, `evalTensor_equivariant_tmul` and
`evalTensor_equivariant` show that for $\sigma\in\mathrm{Gal}(\bar F/F)$,
$\mathrm{evalTensor}(\sigma|_E\cdot t)=\sigma\cdot\mathrm{evalTensor}(t)$: the action of
$\sigma|_E$ on ideles and on cocharacters matches the action of $\sigma$ on the first
tensor factor of $\bar F\otimes_F\mathbb A_F$. The supporting lemmas `classRep_ρ_mk`,
`latRep_ρ_apply`, `classRep_ρ_toMul`, `tensorRep_ρ_tmul`, `resE_apply` and `smul_mk'`
unfold the actions.

## Classes

For a one-cocycle $z$ of $\mathrm{Gal}(E/F)$ in $C_E\otimes X_*(T_E)$,
`levelCocycle F T E hs z` is the cocycle $\sigma\mapsto\mathrm{evalTensor}(z(\sigma|_E))$ of
the absolute Galois group; equivariance gives the cocycle identity, and it is locally
constant because it factors through `resE` (`levelCocycle_isLocallyConstant`).
`levelClass F T E hs z` is its class in `TorusAdeleH1 F T`.

- `levelClass_eq_of_H1π_eq`: cohomologous cocycles have the same class (a coboundary
  $\sigma\mapsto\sigma w-w$ evaluates to the coboundary of $\mathrm{evalTensor}(w)$).
- `levelClass_add`: `levelClass` turns addition of cocycles into multiplication of
  classes.
