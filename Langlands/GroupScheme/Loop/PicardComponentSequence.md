# The component sequence and the connected model quotient

Let $K$ be algebraically closed, put $R=K[[t]]$ and $F=K((t))$, and let $f:G\to H$ be a morphism of smooth commutative affine group schemes over $R$. Assume $G_F$ is connected, $f_F$ is an isomorphism and a presentation of the Grassmannian of $H$ has discrete geometric points. Write $P(M)$ for the geometric points of the local Picard functor of a model $M$, with the topology from its Grassmannian presentation. Its multiplication is given by contracted product, using the twisted torsor theorem.

`Langlands.GroupScheme.Loop.PicardComponentSequenceStatement` starts with a surjective homomorphism $v$ from geometric loops of $G$ onto a group $\Lambda$. Its kernel must consist exactly of the loops whose images in $H$ extend to integral sections with reduction in the identity component. The conclusion `HasPicardComponentSequence` supplies the relative identity component $i:J\to G$ and presentations with finite type stages. For $S=G_K$ the sequence on points is

$$1\longrightarrow S(K)/S^0(K)\xrightarrow{\delta} P(J)\xrightarrow{p}P(G)\longrightarrow 1.$$

The kernel is finite, $p$ is the quotient map given by extension of structure group, and $\delta$ sends the reduction class of each integral point to the Picard class of its loop lifted through $i$. The induced sequence

$$S(K)/S^0(K)\longrightarrow \pi_0P(J)\longrightarrow \pi_0P(G)\longrightarrow 1$$

is exact. There is a unique isomorphism $e:\pi_0P(J)\simeq\Lambda$ agreeing with $v$ on loops via $i$. Its value on each boundary class is the value of $v$ on the corresponding integral section, and those values give the whole boundary image.

`RealizesNeutralQuotient` supplies the relative identity component $j:N\to H$ and the unique $g:J\to N$ over $f$. The loops of $G$ and $N$ identify with the loops of $H$. Under this identification the integral points of $N$ give precisely $\ker v$, and $v$ induces a unique isomorphism from the quotient onto $\Lambda$. Moreover $q:P(J)\to P(N)$ induced by $g$ is surjective, $P(N)$ is discrete, and the kernel of $q$ is open, irreducible and equal to the connected component of the identity. There is a unique isomorphism $P(N)\simeq\Lambda$ inducing $e$ via $q$.

This formulation combines the geometric component sequence of Ngô §3.9 with the quotient in Lemmas 3.9.3–4. It separates the geometric argument from the calculation of the homomorphism $v$ on a cameral cover.
