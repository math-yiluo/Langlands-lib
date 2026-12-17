# A cubic test of the ordinary character

`UnramifiedCubicStatement` poses a test over every nonarchimedean local
field $F$, with $K=F^{\rm sep}$. Take the specific intermediate field
$E$ constructed by `finiteUnramifiedFieldOfDegree F 3`. The statement
includes arithmetic unramifiedness and degree three. Put

$$
 W=\operatorname{Res}_{E/F}\mathbb G_m,\qquad T=\ker(N:W\to\mathbb G_m).
$$

These are `WeilGm.commGroupScheme` and `WeilGm.normOneCommGroupScheme`.
The assertion includes that $T$ is a torus and that $H^1(F,T)$ has
three elements. Its example uses the following particular cocycle.

Choose a lift $\sigma$ of arithmetic Frobenius. In the cocharacters of
$W_K$, let $\nu$ have coordinate one at the inclusion $E\hookrightarrow K$
and zero at the other embeddings. The cocharacter $x$ of $T_K$ is
specified by its image $\sigma\nu-\nu$ under the inclusion. Write
$\pi$ for `localUniformizer F`. The function `atUniformizer` evaluates
a geometric cocharacter at the image of $\pi$ in $K^\times$ using
`coefficientEvaluation`.

For $b=\nu(\pi)$ the required locally constant cocycle $z$ has image
$b^{-1}\gamma(b)$ at $\gamma$ in $W(K)$. This is the transporter
direction from the base point to the chosen point of the norm quotient.
The statement requires triviality on inertia and the two actual values

$$
 z(\sigma)=x(\pi),\qquad z(\sigma^{-1})=(-\sigma^{-1}x)(\pi).
$$

For $y=[z]$ the cup-normalized isomorphism $d$ must give the class of
$x$ in full coinvariants, of order three. There must be a fixed dual
point $\kappa$ with $\zeta=\kappa(x)$ of order three and
$\zeta\ne\zeta^{-1}$. The statement compares the values

$$
 \kappa(d(y))=\zeta,\qquad
 \kappa(d(y)^{-1})=\kappa^{-1}(d(y))=\zeta^{-1}.
$$

## Origin of the example

This is a derived test of the inverse class in Waldspurger E and the
positive transporter direction in Halleck-Dubé. In the sum-zero
embedding lattice the three successive differences of coordinate
vectors generate, sum to zero and are cyclically permuted. Their
coinvariant classes coincide, and sending each difference to one
modulo three detects the common generator. This explains the choice
of $x$ and why order two would fail to distinguish the two values.
The test concerns the torus class and its character. It does not
compute a weighted integral or assert a realization in a specified
regular Lie orbit. This module states the test without proving it.

* Waldspurger E, `waldspurger-endoscopie-changement-caracteristique-preprint`, §1.8 pp. 12–14 and §8.4(1) p. 69, SHA-256 `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`.
* Halleck-Dubé, `halleck-dube-2611-26750-v1`, §15.1 pp. 135–136 and Definition 16.1 pp. 149–150, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.
