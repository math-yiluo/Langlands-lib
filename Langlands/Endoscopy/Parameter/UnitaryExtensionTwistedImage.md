# The image of twisted unitary restriction

`Langlands.Endoscopy.Parameter.UnitaryExtension.twistedImage` proves
[`TwistedImageStatement`](UnitaryExtension.md). Let $H$ have index two in
$W$ and fix $c\in W\setminus H$. Write $\gamma(h)=c^{-1}hc$, $d=c^2$
and $\varepsilon=(-1)^{N-1}$ for $N>0$. Suppose $\chi:H\to\mathbb C^\times$
satisfies $\chi(\gamma(h))=\chi(h)^{-1}$ and $\chi(d)=\kappa\in\{1,-1\}$.
A homomorphism $\tau:H\to\mathrm{GL}_N(\mathbb C)$ occurs as the twist
by $\chi$ of a section's restriction exactly when it has matrix parity
$\varepsilon\kappa$. Equivalently, its twist by $\chi^{-1}$ satisfies
`ForUnitary`.

## Untwisting

Write $T_\chi(\rho)(h)=\chi(h)\rho(h)$. The lemma `characterTwist_inv`
proves $T_{\chi^{-1}}(T_\chi(\rho))=\rho$ by cancelling the two scalar
matrices at each $h$. Applying it to $\chi^{-1}$ gives the reverse
cancellation. Thus for $\rho=T_{\chi^{-1}}(\tau)$ the same section $s$
witnesses either side of
$$
T_\chi(s.\mathrm{restrict})=\tau
\quad\Longleftrightarrow\quad s.\mathrm{restrict}=\rho.
$$
Existence of such a section is `Extendible` for $\rho$. The bilinear
criterion in [`extension`](UnitaryExtensionProof.md) identifies this with
`ForUnitary` for $\rho$, which is `HasParity` at $\varepsilon$.

## The sign at the lift square

Apply [`parityCharacterTwist`](ParityCharacterTwist.md) to $\rho$ and
$\chi$. The two character values in the invariance equation multiply to
one. Since $\gamma(d)=d$, the same cancellation gives $\chi(d)^2=1$,
so the separate sign assumption on $\kappa$ is redundant. The parity
equivalence for the bilinear form gives
$$
\operatorname{HasParity}(\rho,\varepsilon)
\quad\Longleftrightarrow\quad
\operatorname{HasParity}(T_\chi(\rho),\varepsilon\chi(d)).
$$
Substituting $T_\chi(\rho)=\tau$ and $\chi(d)=\kappa$, the proof uses
[`parityMatrix`](ParityMatrix.md) to express the right side by an
invertible Gram matrix $A$ with
$$
\tau(\gamma(h))^t A\tau(h)=A,\qquad
A^t=(\varepsilon\kappa) A\tau(d).
$$
Indeed $\tau(d)=\kappa\rho(d)$, so the right side of the transpose
equation is $\varepsilon\kappa^2 A\rho(d)=\varepsilon A\rho(d)$.

This is the algebraic image calculation in C. P. Mok, *Endoscopic
classification of representations of quasi-split unitary groups*,
`mok-1206-0882-v5`, §2.1 p. 9 (2.1.7)–(2.1.9) and §2.2 pp. 11–13
(2.2.2)–(2.2.8), Lemma 2.2.1, PDF SHA-256
`48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
Substitution of $\gamma(h)$ into (2.1.7) gives the character condition
above. The proof treats actual homomorphisms of abstract groups and makes
no assertion about admissibility or injectivity on conjugacy classes.
