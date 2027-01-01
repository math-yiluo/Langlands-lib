# A boundary Gram identity for growing modes

For two families of vectors $w_i,b_i$ in complex inner product spaces and
complex rates $t_i$, `HasBoundaryGram` is the equality

$$\langle b_i,b_j\rangle=(\overline{t_i}+t_j)\langle w_i,w_j\rangle.$$

The model is $w_i(u)=e^{t_i u}b_i$ on the negative half-line with positive
real parts. The result only uses the Gram identity. The two families can
belong to unrelated spaces.

Write $L_w,L_b$ for synthesis on a finite index set $I$, and $tx$ for
pointwise multiplication. The polarized identity implies that $L_w x=0$
forces $L_b x=0$ by pairing $x$ with itself. Pairing with $tx$ then gives
$L_w(tx)=0$. Thus the boundary map and the derivative $D(L_w x)=L_w(tx)$
are well-defined on the range of synthesis. The same identity makes $D$
accretive. If $z$ differs from all rates, division by $t_i-z$ gives
surjectivity of $D-z$ on that range, so $z$ is outside the spectrum.
Distinct rates and nonzero $b_i$ give independent eigenvectors.

`HasBoundaryGram.exists_subspace` assumes distinct rates of modulus at most
$R>0$ and all $b_i$ nonzero. For any real threshold $\mu$ it supplies a
finite-dimensional subspace $V$ with

$$|I|\le 2(\operatorname{rank} L_b+\dim V).$$

Each $v\in V$ has the form $v=L_w x$ with $L_b x=0$ and

$$\operatorname{Re}\langle v,L_w((\mu-t^2)x)\rangle
\le (\mu+(1+R)^4)\|v\|^2.$$

Indeed, on the boundary kernel the left side equals
$\mu\|v\|^2+\|Dv\|^2$. Apply `AccretiveSubspaceBound` and then take the
kernel of the boundary map on its large subspace. Rank-nullity gives the
stated loss. No lower bound on the distance between rates enters the estimate.
