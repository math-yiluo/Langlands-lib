# First obstruction and variation

For a reference datum as in `InnerTransporter`, assume also that $I=I_1$
is connected reductive. Write
$A(I)=\operatorname{Hom}(\pi_0(Z(\widehat I)^\Gamma),\mathbb C^\times)$,
using the fundamental group for the character module of the dual centre.

## Duality input

`AdelicDualityLaws` isolates two properties of the evaluations of Kottwitz,
*Stable trace formula: elliptic singular terms* (1986), Theorem 2.2 and
Lemma 2.4, pp. 374–376. They are hypotheses for arbitrary cocycles of $I$.
The map $\beta$ of (2.2.1) has kernel the image from diagonal coefficients.
For a locally constant quotient cocycle $z$ and a locally constant cocycle
$b$ in the corresponding twist of $I(B)$, with $B=\bar F\otimes_F\mathbb A_F$,
the evaluation of $[\bar b z]$ is $\beta([z])$ times the value of (2.3.1)
on $b$. The second evaluation is only used on such pairs. The two laws
suffice here and do not prescribe a normalization on tori.

## Consequences for the transporter

`HasDerivedObstruction` applies the first map to the class of §6.2.
`HasDerivedInvariant` applies the second map to the difference torsor of
§6.4. Its cocycle is the coordinate expression for $h^{-1}\sigma(h)$,
where $h$ carries $\gamma$ to $\gamma'$ over $B$.

`DerivedObstructionStatement` gives the following conclusions under the
stated duality hypotheses for elements in the reference geometric class.
Both values exist uniquely. The first obstruction is trivial exactly when
the derived adelic orbit meets the rational points, and

$$
\operatorname{obs}_1(\gamma')=\operatorname{obs}_1(\gamma)
\operatorname{inv}_1(\gamma,\gamma').
$$

These are the assertions of §§6.3–6.4, p. 382, before the projection of
§6.5. The invariant is defined by a transporter and a twisted cocycle.
Its independence of these choices is part of the conclusion.
