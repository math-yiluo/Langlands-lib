# Descent and the Weil cocycle law

`zParameter` proves [ZParameterStatement](ZParameter.md). For a lift $x$ of $w$ write $B(x)=f(x)s(w)^{-1}$. Let $\pi$ denote the [projection on dual groups](ZProjectionProof.md).

## Descent

For two lifts $x,y$ of the same element, $B(x)B(y)^{-1}=i(xy^{-1})$. Projection kills this element. Thus composition with any section of the endoscopic extension gives the same function $b$ on $W$, and the defining condition determines it uniquely. The datum supplies a continuous section. Composition with it proves continuity of $b$ since $B$ and $\pi$ are continuous.

## Cocycle calculation

The proof of `conj_new` writes $f(x)=B(x)s(w)$. The factor $B(x)$ acts trivially on the new centre, so conjugation by $f(x)$ acts there as $w$. Restriction of the new centre to the dual kernel torus is equivariant by `pull_dualAct`, which applies [Galois equivariance of the induced map on fundamental groups](../../GroupScheme/AlgebraicFundamentalGroupMapProof.md) to the kernel inclusion.

For arbitrary $x,y$ the identity

$$
 B(xy)B(x)^{-1} = f(x)B(y)f(x)^{-1}
$$

reduces the computation to conjugation. Write $B(y)=j(t)i(h)$ by generation. Conjugating the second factor gives $i(xhx^{-1})$ by the restriction of $f$ to the kernel. Projecting therefore leaves only the restriction of $w(t)$, giving $b(wv)=b(w)w(b(v))$ for $v=p(y)$.

The criterion for $b(w)=1$ follows from the kernel of $\pi$. For the change of embedding, the ratio of the components of $g$ and $f$ is $j(\nu(w))$, so applying $\pi$ gives the restriction of $\nu(w)$.
