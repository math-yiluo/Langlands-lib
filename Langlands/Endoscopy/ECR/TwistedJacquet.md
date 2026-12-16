# The stable packet calculation by twisted transfer

This is the linear argument of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C.3](https://arxiv.org/abs/2410.13504v3), including the use of Lemma C.2.2 in Lemma C.3.1.

## Inputs

`TwistedJacquet` uses common complex spaces for the successive ranks on each side. The intended ordinary space $V$ consists of **stable** finite characters. The twisted space $W$ records twisted characters, so all asserted equalities in $W$ concern values on the twisted component. The map from $V$ to $W$ is assumed injective and commutes with the one-step derivatives. In the application this map includes the averaged restriction to the connected component before twisted transfer. There is no injectivity hypothesis on unstable characters.

The two endpoint equalities represent (ECR1) for the stable source and target sums. On the twisted side the divided derivative of order $k$ of the source is assumed to equal $\varepsilon$ times the target, and the next divided derivative vanishes. The scalar is complex here. The module does not establish rationality or compute twisted general linear derivatives. The two linear maps `read` and `readNext` identify the coefficients of the ordinary derivatives of the stable sum with the sums of the indicated constituent derivatives $D$ and $E$. The former also identifies `finish` with the unweighted target packet.

## Deductions

`commutes` proves commutation with the divided powers by induction on powers and linearity for the factorial factor. Injectivity yields `stable_top` and `stable_above`. In `vanish`, each coefficient of the sum at order $k+1$ is zero. Given natural multiplicities at this order, every individual coefficient vanishes.

`HighestRule` states the fixed-order conclusions of Lemma C.2.2 used here. If $E(p)=0$ and $D(p)\ne 0$, then $D(p)$ is a single irreducible with multiplicity one and equality $D(p)=D(p')$ forces $p=p'$. In the cited application the differentiating representation is not conjugate-self-dual. Given this rule and a multiplicity-free source, `HighestRule.simple` reduces the sum at a nonzero coordinate to its unique contributing occurrence. `stable` now gives `PairedPacket.StableDerivative`, deriving effectivity in degree $k$ as well. With a nonempty multiplicity-free target its `scalar` theorem gives $\varepsilon\in\{0,1\}$.

`datum` combines this result with the explicit two small-order hypotheses for the scalar recursion. `side` uses a compatible scalar datum to present a `Spectrum.StableSide` for the ordinary endoscopic comparison. The output map sends a formal vector to its coefficient at the chosen target label times `finish`. On the target packet line this has the required value, since that coefficient in the unweighted packet is one (`side_finish`). This construction makes no claim that individual target characters are stable. The actual character spaces, transfer and the representation-theoretic hypotheses above remain inputs.
