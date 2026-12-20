# Constructing a lattice by taking annihilators

This construction supplies the lattice for the inverse character test in the regular nilpotent coefficient calculation motivated by [AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3). The proof works over any nonarchimedean local field. For a symmetric nondegenerate form $\beta$ and a nontrivial continuous unitary additive character $\psi$, the character pairing from $\beta$ is self-dual by `isSelfDualBicharacter_pairingCharacter`. We use a second pairing $B(m,y)=\beta(dm,y)$, assumed skew-symmetric. The projection $q$ satisfies $B(qm,y)=B(m,y-qy)$.

`Langlands.Endoscopy.Tempered.adaptedLattice` proves `AdaptedLatticeStatement`. Write $U^\circ$ for the set of $m$ satisfying $\psi(B(m,y))=1$ for every $y\in U$. Take any compact open additive subgroup $K$. Set

$$
A=(qK)^\circ,\qquad S=A\cap q^{-1}(A^\circ).
$$

The compactness of $qK$ gives openness of $A$ by the annihilator theorem for $\beta$. Skew-symmetry gives $K\cap A\subseteq S$, so $S$ is open. Isotropy of the image of $q$ gives $qY\subseteq A$. Thus $qS\subseteq S$, $qK\subseteq S$ and $(1-q)A\subseteq S$. Testing against the last two subsets shows $S^\circ\subseteq S$ by adjointness of $q$ and $1-q$. Conversely, for $m,y\in S$ the two terms of $B(m,y)=B(qm,y)-B(qy,m)$ are both trivial under the character. Hence $S=S^\circ$.

Choose a linear map $c$ with $dcd=d$ by splitting the image and kernel of $d$. For a compact open subgroup $U\subseteq S$, the set $cd(S)$ lies in the compact set $C=c(U^\perp)$, where the perpendicular now uses $\beta$. Take a compact open subgroup $M$ containing $C\cup qC$. Then

$$
L=S\cap M\cap q^{-1}M
$$

is compact, open, stable under $q$, and contains $cd(S)$. Replacing $y\in S$ by $cdy\in L$ preserves $B(m,y)$ by skew-symmetry. It follows that $L^\circ=S=L+\ker d$.

For every $t\ne 0$, linearity of $q$ preserves stability of $tL$, and applying the membership test to $t^{-1}m$ gives

$$
dm\in tL^\perp\quad\Longleftrightarrow\quad m\in tL+\ker d.
$$

If $B(m,y)=\beta(x,b(m,y))$ for a biadditive $b$, then
$\beta(-t^{-2}x,b(m,tz))=-t^{-2}B(m,tz)=-\beta(z,t^{-1}dm)$.
Here the scalar in the second variable passes through $B$ by bilinearity. The sign inverts the character and leaves its triviality unchanged. Thus testing the inverse character on all $tz\in tL$ gives the same condition.
