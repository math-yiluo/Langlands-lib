# Proof of the section criterion and closed embedding for a z-pair map

`Langlands.Endoscopy.TwistedTransferFactor.zPairMap` proves `ZPairMapStatement` in the coordinates of Kottwitz–Shelstad §2.1, p. 18, as used at the end of the proof of Lemma 2.2.A in §2.2, p. 23.

Put $r(x)=x c(p(x))^{-1}\in\ker p$. Any extension with $\xi c=d$ has to satisfy
$$\xi(x)=i(r(x))d(p(x)).$$
The right side is continuous. In the product $xy$, the conjugate of $r(y)$ by $c(p(x))$ is $r(x)^{-1}r(xy)$. Applying the compatibility condition to this identity proves multiplicativity. Evaluating on the kernel and the section gives the required restrictions. In the other direction, applying a given $\xi$ to the defining conjugation identity proves compatibility.

To recover the coordinates from the image, put $s(b)=b\xi(c(q(b)))^{-1}$. Then $(s,q)\xi=(i\circ r,p)$. The map $(r,p)$ has the continuous left inverse $(h,t)\mapsto h c(t)$, and $i$ is an embedding. The composite is therefore an embedding, which implies that $\xi$ is an embedding. Its image is the preimage under $s$ of the closed image of $i$. Indeed, from $s(b)=i(h)$ we get $b=\xi(h c(q(b)))$.

Finally $\rho=\pi\xi c$ satisfies $\rho p=\pi\xi$ by the formula for $\xi$ and triviality of $\pi i$. Evaluating this equality on $c$ proves uniqueness. This is the section independence underlying the formula on p. 23 for the parameter of the central character.
