# Chamber hits from tests on measured representatives

Suppose `TwistedOrbits` with scalar $m$ presents the untruncated action of $Y$ on $M$ through an equivariant family $f$ and a gluing homomorphism $\mu$ satisfying `ActionPresentation`. Require compatibility with Frobenius. Write $p_c$ for the prescribed twist of class $c$. As in `PresentedTwistMass`, take a Frobenius-invariant homomorphism $\kappa:Y\to W$ to an abelian group and an injection $u:S\to W$ on the twist indices. Assume that for every geometric point of the degree-zero group, its twist index maps under $u$ to $\kappa$ of its inclusion. The class map `classIndex` is
$$
   i(c)=-u^{-1}(\kappa(\mu(p_c))),
$$
where the inverse on the image is extended by a choice outside the image. This map does not use the truncation parameter.

The theorem `component` compares the glued twist of any presenting object to the glued twist of its representative. The arrow to the representative changes the twist by Frobenius conjugation, which disappears under $\kappa\circ\mu$. For an object with point $x$ and twist $p$, equivariance and compatibility with Frobenius give $\mu(p)\tau(f(x))=f(x)$. By the degree translation rule and Frobenius invariance of height, $\mu(p)$ has degree zero. The kernel condition lifts it to the geometric group, so $\kappa(\mu(p))$ lies in the image of $u$. The choice of extension therefore has no effect for a class occurring in a cell.

`hits` assumes the geometric degree restriction and Frobenius compatibility of `TruncatedTwistMass`, together with the scalar equality $\#G^0(k)=b q^r m$. The cut hypothesis tests each global translate of the image of a chosen representative. It requires membership in the restricted space exactly when the translate's height gives a hit at the representative's cell. This suffices on all objects. Indeed, if a presenting arrow $a$ carries an object to its representative, replace the translating element $g$ by $g\mu(a)^{-1}$ on that representative. This gives the same point and hence the same height, which also equals the original height plus the degree of $g$.

Finally `MeasuredOrbits.normalized` gives the fibre masses, and the preceding component calculation identifies the twist index with $-i(c)$. Applying `presentedHitLabelling` constructs the labelled quotient with the required hit masses.
