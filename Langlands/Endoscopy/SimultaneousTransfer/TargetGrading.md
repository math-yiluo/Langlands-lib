# Stable cuspidality of the leading components

The target inclusion in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, I.4.12, p. 97, (2), takes the leading proper components
in stable cuspidal spaces. This module isolates a sufficient criterion for
that inclusion on the orbital quotients in a `LocalFamily`.

At degree $n$, `survives` means that a regular top point avoids all
irrelevant Levi images and the relevant ones with label of degree greater
than $n$, allowing stable conjugacy and central translation in the
auxiliary space. The defining equations of a simultaneous family and
vanishing in higher degrees force any nonzero top evaluation to survive.
Indeed the indicated restrictions vanish, and `TargetLevi.avoids_of_ne`
uses stable covariance to propagate their vanishing.

Fix a relevant pair and take a further stable Levi with compatible measures
and auxiliary data. Its `boundary` consists of regular points that stay
regular under both embeddings and fail to survive at the top. `detects`
means that evaluations there separate the lower stable quotient from zero.
`nested_zero` evaluates the two successive normalized restrictions and
uses the relevant-pair equation to replace the intermediate class by the
corresponding component. The resulting top evaluation vanishes at every
boundary point. Separation thus kills this further restriction.

`TargetGeometry` asks that vanishing of all such detecting restrictions
suffice for membership in the specified stable cuspidal submodule. For
instance, this follows if that submodule contains the joint kernel of a
collection of proper restrictions each with separating boundary. The
criterion concerns individual stable classes and the incidence of Levi
embeddings. Verification of the criterion on a given family is a separate
geometric input. `targetLeading` applies it to any component with a proper
label, using coverage to write that component as a relevant pair. This
proves `Layers.TargetLeading` under the descent laws and the criterion.
