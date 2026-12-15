# Signs of twists of the averaged period form

Let $M$ be a CM field with conjugation $\sigma$, let $\psi$ be a rational bilinear form on $M$, and write $B$ for its average over a trace-orthogonal basis with the positive inverse diagonal weights. `averageTwist` is the form $(x,y)\mapsto B(x,cy)$.

The balancing identity for the trace basis gives $B(ax,y)=B(x,\sigma(a)y)$. In particular the row $B(1,c\,\sigma(x)y)$ recovers the twist. If $\psi$ is alternating then $B$ is alternating too. When the twist is alternating and its row is nonzero, `averageTwist_fixed` gives $\sigma(c)=c$. Indeed the row of $B$ at $1$ kills $(\sigma(c)-c)M$, which would be the whole field if the two elements differed.

Let $J,J'$ square to $-1$ in the real tensor algebra. Suppose $\psi(x,xJ)>0$ and $B(x,cxJ')>0$ after extension to the reals for every nonzero $x$. The first inequality persists under averaging because each basis element acts invertibly and each weight is positive. For a fixed $c$ under conjugation, `averageTwist_sign` shows that every real algebra homomorphism $\varphi$ to $\mathbb C$ satisfies

$$\varphi(c)\varphi(J')=r\varphi(J)\qquad (r>0).$$

The two squares give a real ratio since $\varphi(c)$ is real. Multiplication by $cJ'-rJ$ has a nonzero kernel, since otherwise finite dimensionality would make this multiplication surjective despite the vanishing of the image under $\varphi$. Substitution of a nonzero kernel vector into the two inequalities gives the sign. This comparison applies to the change between an averaged period form and a polarized restriction on the same CM field.
