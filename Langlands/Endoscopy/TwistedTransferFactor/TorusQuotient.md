# The abstract norm quotient from the fixed characters

`Langlands.Endoscopy.TwistedTransferFactor.TorusQuotientStatement` constructs the quotient homomorphism $\xi:T\to U$ of split tori over an algebraically closed field from an identification $X^*(U)\simeq X^*(T)^a$, where $a$ is an automorphism of $T$. It states uniqueness with prescribed character pullback, the universal property for invariant homomorphisms into split tori, surjectivity on geometric points and the formula for the kernel.

## The lattice and the geometric points

In Kottwitz–Shelstad (KS) §3.2 the abstract norm of a torus is the projection to $T_a=T/(1-a)T$. Its characters pull back to precisely the characters trivial on $s a(s)^{-1}$, equivalently those fixed by precomposition with $a$. `InvariantLatticeMap a f` says that $f:X^*(U)\to X^*(T)$ is injective with this exact image. The statement requires $\xi^*=f$, $\xi\circ a=\xi$, and unique factorization through $\xi$ of every map $g:T\to V$ to a split torus satisfying $g\circ a=g$.

For the field $K$ of definition the required sequence on points is
\[
 T(K)\xrightarrow{s\mapsto s a(s)^{-1}}T(K)\xrightarrow{\xi} U(K)\longrightarrow 1.
\]
Algebraic closedness matters here. KS §3.2 only places the image of rational points over a general ground field inside the points of the quotient. No finite order condition on $a$ enters the statement.

For the map in KS (3.3.1), $a$ acts on a pinned torus and the dual torus identification specifies $f$. The point conclusions are the `onto` and `kernel` conditions in [NormChart](../SimultaneousTransfer/GeometricNorm.md). This statement starts from the identified character lattice. It does not choose the identification or the endoscopic group.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§3.2–3.3 pp. 26–27, the abstract norm for abelian groups and the torus identification before (3.3.1). The universal property and point sequence express the quotient in terms of character lattices.
