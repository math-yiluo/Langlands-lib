# Constant sections along the arc

`ArcCentreStatement` is the constant-section step for the boundary of
Ngô, §3.9. It assumes `KostantCentralizerComponentsStatement`. Let $K$ be
algebraically closed and let the split pinned group satisfy
`GoodCharacteristic`. Use the adjoint action and Kostant section with the
normalized cameral comparison. On the disc assume finiteness of the cameral
algebra, smoothness and affineness of the pulled back regular centralizer
$H$, and invertibility of the comparison over $K((t))$.

For a scheme-theoretic centre $Z$ as supplied by the statement, parametrize
$Z(K)$ bijectively by $\operatorname{Hom}(X/Q,K^\times)$ with $Q$ the root
span. Apply the centre homomorphism to the constant section along the arc.
These sections meet every component under `reductionComponent`. The generic
comparison of the loop given by the section for $\psi$ is `weilCentre` for
$\psi$ extended into $K((t))^\times$. Thus every character is evaluated by
its class modulo the roots, with values constant on the cameral cover.
