# Twisted points on a Frobenius cycle

A closed place of degree $n+1$ motivates a cycle of $n+1$ geometric factors. In coordinates transported along the cycle, the shift uses the identity on each successive edge and the return map on the edge from $n$ to $0$. This module works with such coordinates as input.

Let $P$ act on $M$, with compatible automorphisms $\sigma$ of $P$ and $\tau$ of $M$. `shift` on $M^{n+1}$ sends $(x_0,\ldots,x_n)$ to $(\tau x_n,x_0,\ldots,x_{n-1})$. The inverse shifts in the other direction using $\tau^{-1}$. The analogous `groupShift` using $\sigma$ is multiplicative. These maps respect the pointwise action.

`equivalence` identifies the twisted action groupoid for $(\sigma,\tau)$ with that for the shifts. It takes a point $x$ with $p\tau(x)=x$ to the constant tuple at $x$ with twists $(p,1,\ldots,1)$. An arrow $g$ maps to the constant tuple at $g$. Equivariance follows by the twisted conjugation formula at the first factor and ordinary cancellation at each other factor.

To prove coverage, take a twisted tuple with points $y_i$ and twists $p_i$. Set $g_0=1$ and $g_{i+1}=p_{i+1}g_i$. The fixed equations give $g_i y_0=y_i$ by induction. At the first factor they give
$$
  (p_0\sigma(g_n))\tau(y_0)=y_0.
$$
Thus the pair $(y_0,p_0\sigma(g_n))$ is a return-map twist. Acting by the tuple $g$ on its image recovers the given tuple on both points and twists.

Fix an arrow $g$ between two images. The identity twists on successive edges force $g_{i+1}g_i^{-1}=1$, so $g$ is diagonal. The equations at the first factor show that $g_0$ is an arrow between the original objects. Its diagonal image is $g$. If $a$ is another lift, evaluating $\operatorname{diag}(a)=g$ at zero gives $a=g_0$. This proves uniqueness of the lift of each specified arrow and hence the transporter bijections. `ActionPresentation.equivalence` finishes the proof, including the case $n=0$.
