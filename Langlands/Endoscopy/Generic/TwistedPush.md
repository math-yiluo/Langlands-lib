# Twisted conjugation and tensor tests

`IsTwistedPush` specifies a bilinear map $P$ on Schwartz–Bruhat tests by integration against every test on $G$. It pushes a tensor $u(a)b(m)$ restricted to $G\times V$ along
$$ (a,m)\longmapsto a\,\iota(m)\,\theta(a)^{-1}. $$
Here $V$ is open and conjugation invariant in $H$, and the continuous homomorphism $\iota$ has image fixed by the continuous automorphism $\theta$. Both Haar measures are also right invariant. The ambient group $G$ is locally compact, Hausdorff and totally disconnected.

`TwistedPushStatement` compares two tensors. Suppose $u$ has mass one and $d$ times the mass of $v$ is one. Suppose $P(v,b')$ is a twisted conjugate pullback of $f$, and $b'$ agrees with $b$ on all conjugation-invariant distributions on $H$. Then
$$ P(u,b)-d f\in\mathrm{twistedDifferences}(\mu,\theta). $$
This is an algebraic span of differences, so equality holds on every twisted-invariant distribution. In particular one can take $b'=b$ or a conjugate pullback of $b$.

The criterion is derived from the tensor construction for descent in Varma, *On descent and the generic packet conjecture*, Lemmas 5.17 and 5.28(a), for trivial auxiliary character. The variable $a$ corresponds to the inverse of the conjugating element in that convention. One tensor represents a normalized lift from the fixed group. In the other the twist of the compact character can change the integral in the first variable, producing the inverse mass factor $d$. Existence of the pushforward as a test, its value on this second tensor and the mass calculation are hypotheses. The criterion assumes no character expansion or packet identity.
