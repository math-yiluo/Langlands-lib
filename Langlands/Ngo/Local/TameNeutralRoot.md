# Equivariant roots in the neutral subgroup

`TameNeutralRootStatement` is an auxiliary divisibility result for the local comparison between the component formula of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3 (pp. 72–73), and the marked maps in §5.5 (p. 98). It arises when one wants to realize a neutral point as a norm from a chosen branch of the cover.

Let $F/k((t))$ be a finite extension with tame coordinates $c$ and generator $\sigma$ as in `IsGenerator`, with $k$ algebraically closed. Let $M$ be a free abelian group with endomorphism $s$ and take $n$ with $s^n=1$ and $n\ne 0$ in $k$. In the branch application $n$ is the size of the stabilizer. The statement only needs these two conditions on $n$.

A point $p:M\to F^\times$ is equivariant if $p(sx)=\sigma(p(x))$. The condition `tameNeutral c s p` means that its values are integral units and their residues are trivial on all $x$ whose class in $M/(s-1)M$ is torsion. The assertion is that every such equivariant point has an $n$th root $q$ which is again equivariant and neutral. The equality $q^n=p$ holds on every character.

The role of neutrality can be seen from the cyclic sum $N=1+s+\cdots+s^{n-1}$. Its kernel consists of the classes that become torsion in the quotient, so the residual character factors through $nN(M)$. An extension of this character to $M$, composed with $N$, gives compatible choices of residual roots. The nonvanishing of $n$ in $k$ allows simple root lifting with these prescribed residues.
