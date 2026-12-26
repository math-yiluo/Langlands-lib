# Galois-fixed classes of adelic torus points as invariant idèle-class tensors

The module `Langlands.Stabilization.Elliptic.TorusShaBridge` identifies the Galois localization
kernel `GaloisKernel T` of a torus $T$ over a number field $F$, split by a finite Galois extension
$E \subseteq \bar F$, with the invariants of $C_E \otimes X_*(T)$ modulo the image of the
invariants of $J_E \otimes X_*(T)$. Here $X_*(T)$ is the cocharacter representation of
$\operatorname{Gal}(E/F)$ over $E$ (`GlobalTateNakayama.latRep`) and the tensor products are
`GlobalTateNakayama.tensorRep` and its idèle analogue. This is the bridge between the torsor
description of $\ker^1(F, T)$ and the cohomology of idèle classes in J. Tate, *The cohomology
groups of tori in finite Galois extensions of number fields* (1966).

## Evaluation of invariant tensors

The Library's `GlobalTateNakayama.evalTensor` evaluates an idèle-class tensor $c \otimes \nu$ as the
class of $\nu(c)$ in $T(\bar{\mathbb A})/T(\bar F)$. `evalTensor_fixed` shows that invariant tensors
evaluate to Galois-fixed classes, and `evalFixed` is the resulting homomorphism to
`TorusHasseConnecting.FixedClasses T` (`evalFixed_apply`). For affine $T$ it is injective
(`evalFixed_injective`, from `evalTensor_injective`), and for a torus it is surjective
(`evalFixed_surjective`, from `exists_evalTensor_eq`).

## Rational classes

`tuLin` is the tensor description of the idèles of $E$ as units of $E \otimes_F \mathbb A_F$, and
`coordEquiv` identifies $J_E \otimes X_*(T)$ with the points of $T$ over $E \otimes_F \mathbb A_F$
through the Library's `AdelicLocalization.evalEquiv` for split tori. `quot_tensor_eq` and
`evalTensor_quot` compute the evaluation on the image of an idèle tensor, and `tuLin_tensor_smul`
and `conj_coordEquiv` show that `coordEquiv` intertwines the Galois actions. `rational_iff` is the
key comparison: a Galois-fixed class comes from a Galois-fixed adelic point exactly when the
corresponding invariant idèle-class tensor comes from an invariant idèle tensor; the Library's
`AdelicLocalization.fixed_point` descends fixed adelic points to $E \otimes_F \mathbb A_F$.

## The Galois localization kernel

`toH1` is evaluation followed by the connecting map `TorusHasseConnecting.connecting`. By
`connecting_eq_one_iff` and `rational_iff`, its kernel is the image of the invariant idèle tensors
(`ker_toH1`); by `connecting_mem_galoisKernel` and `exists_connecting_eq` its range is
`GaloisKernel T` (`mem_range_toH1`). Hence `galoisKernelEquiv`: for a torus $T$ split by $E$,

$$(C_E \otimes X_*(T))^G / \operatorname{im}\,(J_E \otimes X_*(T))^G \;\simeq\;
\operatorname{GaloisKernel} T.$$
