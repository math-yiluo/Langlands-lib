# Reading a divided derivative in the target rank

The natural multiplicity calculation `Packet.CuspidalDerivative` works on labels $U$ covering all ranks. The character comparison `TwistedJacquet` has separate types of labels in the source and each target. This module connects the two presentations of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Definition C.2.1 and Lemmas C.2.2 and C.3.1](https://arxiv.org/abs/2410.13504v3).

Let $s:I\hookrightarrow U$ and $t:J\hookrightarrow U$ include the labels of two ranks. For a natural linear endomorphism $F$ on the finite multisets over $U$, `DerivativeRank.coeff` is given by

$$D(p)(q)=\frac{(F^k[s(p)])(t(q))}{k!}\in\mathbb C.$$

Here $[a]$ denotes a single copy of $a$. `DerivativeRank F k s t` assumes that every $F^k[s(p)]$ is supported in the image of $t$ and that its coefficients are divisible by $k!$. These are the target rank and integrality properties in the description of the divided derivative after Definition C.2.1. The formula defining `coeff` makes sense without these hypotheses.

`effective` cancels the nonzero factorial to recover natural coefficients. `power_zero` and `power_eq` use the support condition to recover vanishing and equality of powers from the restricted vectors. Conversely, a nonzero restricted vector implies a nonzero power. The target may be empty if the power vanishes.

`rule` uses two consecutive rank conditions with a common source and the one-step `CuspidalDerivative` hypotheses. When the next derivative vanishes, the nonzero undivided power at order $k$ is a factorial multiple of a singleton by `CuspidalDerivative.highest`. Its label comes from the target, and injectivity of $t$ gives precisely a singleton after division. `CuspidalDerivative.unique` and injectivity of $s$ give uniqueness of the source. This proves `HighestRule`. `stable` applies it and effectivity in the next rank to the stable character calculation for a multiplicity-free source packet, assuming the twisted transfer diagram and its character identities.
