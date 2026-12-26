# Persistence and trace duality for a centralizer frame

`Langlands.Endoscopy.Tempered.centralizerFrame` proves `CentralizerFrameStatement`.

Choose a continuous linear left inverse $p$ of $C_x$. The map
$$
M_w(z)=([i(w),i(z)],p(z))
$$
is injective at $w=x$. Indeed its first component forces a kernel vector to
be $C_x(b)$ and then the second forces $b=0$. Both $M_w$ and $p C_w$
remain injective near $x$ by openness of injectivity in operator norm.
Since $p C_w$ is an endomorphism in finite dimension, for any $z$ commuting
with $w$ choose $b$ with $p C_w(b)=p(z)$. The two vectors $C_w(b)$ and $z$
have the same image under $M_w$, proving the assertion on nearby centralizers.

Take a continuous left inverse of $i$ and apply it to the commutator with
$i(x)$ to obtain $d$. Its kernel is exactly the image of $C_x$. For the
trace pairing $\beta$ the kernel hypothesis identifies $\ker q$ with the
right orthogonal complement of that image. The dimension formula for
orthogonal complements, using zero left radical, gives
$$
\dim \ker q+\dim B=\dim Y.
$$
Cyclicity of the trace and commutation with $x$ give
$\operatorname{im}d\subseteq\ker q$. Rank-nullity for $d$ and $q$ gives
equality and surjectivity of $q$.
