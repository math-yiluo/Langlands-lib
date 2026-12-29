# Forward continuity on a single Levi

`LeviTraceContinuityStatement` is a derived part of the forward continuity assertion in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.4, p. 433. It uses the real inner-type group, twisted space with topological actions, unitary character, inner-type Levi, elliptic section and realizations, height and Haar measure of `LeviTraceTransformStatement`.

Suppose a complex linear map $\Phi$ on smooth compactly supported twisted tests takes values in the Paley–Wiener space of the chosen Levi. Assume at every imaginary parameter it agrees with the induced traces, as specified by `LeviSection.TraceValues`. Fix any base point $\delta$ and write group tests as twisted tests by `OmegaRepresentation.fromChart`. Then `PW.Data.ContinuousOnTests` holds for the resulting map $T$.

* $T$ is continuous from the locally convex inductive limit of group tests to the inductive limit Paley–Wiener space.
* For each compact support bound $K$ there is one positive radius $r$ and a continuous linear map from tests supported in $K$ to the Paley–Wiener stage of type $r$ which recovers $T$ under the inclusion of that stage.

Here the topology on each fixed support controls all invariant derivatives on compact sets. The radius may depend on the support bound and the chart. The proof only needs the size function specified as an argument. Membership of each image in the Paley–Wiener space is assumed, so this assertion alone gives neither existence of the transform nor a growth estimate for the induced traces before continuation.
