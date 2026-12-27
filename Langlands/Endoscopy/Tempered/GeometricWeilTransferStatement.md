# The regular transfer coefficient from root expansions

`GeometricWeilTransferStatement` combines the root-space calculation in
AGIKMS, Lemma D.3.1, pp. 186–187, with the cancellation in Lemma D.3.2.
It is a conditional reduction. The geometric expansions, the change of
first factor and the Kottwitz identities have separate mathematical origins.

Over a nonarchimedean local field $F$ of characteristic zero with algebraic
closure $K$, take nested Galois root sets $R_H\subseteq R$ for the same
action, with $a$-data on $R$. Fix even Galois-equivariant units $b_\alpha$
on $R$. Let $V,V',S,U,U'$ be finite-dimensional $F$-spaces with module
topology. Suppose given linear identifications $V\simeq S\times U$ and
$V'\simeq S\times U'$ under which the half-diagonals of $\beta,\beta'$
are $q_S+q$ and $q_S+q'$, with the polar form of $q_S$ separating vectors.

On $U$ take quadratic forms $Q,q$ with the expansions
$$
2Q(x)=\sum_{\alpha\in R}c_\alpha P_\alpha(x)P_{-\alpha}(x),\qquad
2q(x)=\sum_{\alpha\in R}c_\alpha b_\alpha P_\alpha(x)P_{-\alpha}(x)
$$
in $K$. Here $\dim_F U=|R|$, the $F$-linear maps $P_\alpha:U\to K$
are equivariant and separate vectors, and the $c_\alpha$ are even
equivariant units. Assume the corresponding expansion hypotheses on
$U'$ for $Q',q'$ and $R_H$ with the same $b$ and possibly different $c,P$.

Let $d$ be the product over symmetric Galois orbits in $R\setminus R_H$
of the sign $+1$ for a root norm $b_\alpha$ and $-1$ otherwise, using
the selected representative of each orbit. For nonzero complex first
factors $I,I_0$ and a common nonzero factor $w$, assume $I_0=I d$.
For a unitary additive character $\psi$ and three nonzero complex functions
of the character, write $\epsilon_S,\epsilon_T,\epsilon_{T'}$ for their
values at $\psi$. Set
$$
\Delta_{\mathfrak w}=\frac{\epsilon_T}{\epsilon_{T'}}(I w)^{-1},\qquad
\Delta_{\rm opp}=(I_0 w)^{-1}.
$$
Then the Fourier transfer factor for $\psi,\beta,\beta'$ times
$\Delta_{\mathfrak w}/\Delta_{\rm opp}$ equals
$$
\frac{\gamma(Q,\psi)}{\gamma(Q',\psi)}\frac{\epsilon_T}{\epsilon_{T'}}.
$$
Here $\gamma$ is the Weil index of the indicated quadratic character.
If the two indices equal $\epsilon_S/\epsilon_T$ and
$\epsilon_S/\epsilon_{T'}$, respectively, the coefficient is one.
