# Compact charts of actual semistandard Weyl fiber comparisons

Waldspurger, [*La formule de Plancherel pour les groupes p-adiques*](https://doi.org/10.1017/S1474748003000082), IV.1, pp. 275–278, describes the fixed compact realizations of the induced coefficient spaces. This module compares the intrinsic compact picture of a twisted orbit representative with the dynamic compact chart of the base inducing object.

`CoefficientFiber.fiberEquiv_eval` evaluates the identity translation from the source-normalized dynamic coefficient fiber to the intrinsic one. The value is the identity conjugate (`conjugateValue`) of the dynamic value. The generic lemmas `trans_transport_symm_apply` and `trans_transport_apply_eq` say that, into an irreducible admissible representation, a fiber identification followed by product transport does not depend on the inducing equivalence.

`sourceBackEquiv` is the explicit identity of carriers from the intrinsic reading of the dynamic source object at one to the twisted representative. `sourceFiberEquiv'` is the source fiber identification built with it. `sourceFiberEquiv'_symm_apply` relates it to `sourceFiberEquiv`. `sourceValue` computes the untwisted values after the twist comparison: they are the identity conjugates of the intrinsic untwisted values.

`sourceChart z` reads the intrinsic compact picture of the twisted representative at the torus coordinate `z` in the dynamic compact chart of the base object at the shifted parameter. `sourceChart_apply` unfolds it. `sourceChart_eq` shows that it does not depend on `z`: both compact values are the identity conjugate of the intrinsic compact value.
