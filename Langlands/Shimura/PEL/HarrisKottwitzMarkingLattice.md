# The primal lattice of a dual marking

Let $B$ over $k$ have a nondegenerate alternating form $\psi$ and a free self-dual $R$-lattice $\Lambda$, where $k$ is the fraction field of $R$. Let $S$ be a vector space over $L$, with $O$ the image of $W\to L$. Suppose $i:k\to L$ reflects and preserves integrality for these rings. A semilinear map $f:B\to S^*$ spans $S^*$ over $L$. Assume a surjective linear map $H:S^*\to S$ satisfies

$$f(x)(H f(y))=i(\psi(x,y)).$$

`markingLattice W f Λ` is the submodule $N$ of $S$ on which $f(\Lambda)$ takes values in $O$. This construction passes from coordinates on the dual of a rational Dieudonné module to a lattice on the module itself. The normalization of the polarization is included in $H$.

`markingLattice_spec` proves `MarkingLatticeSpec` by linear algebra. The form $\varphi(u,v)=u(Hv)$ is alternating on the spanning image. Expanding at $f(a+b)$ gives skew symmetry there, which extends to the entire dual by induction on both spans. A further span induction gives alternation. By `extendedLattice_selfDual` the $O$-span $C$ of $f(\Lambda)$ is self-dual under $\varphi$. Testing on $f(\Lambda)$ is equivalent to testing on $C$, so skew symmetry gives $Hu\in N$ precisely for $u\in C$. Surjectivity then gives $N=H(C)$. Finite generation follows by restricting scalars along the surjection $W\to O$, and the image spans $S$ over $L$.

Self-duality now says that $u$ takes integral values on $N$ if and only if $Hu\in N$. In particular $f(x)$ is integral on $N$ exactly when $x\in\Lambda$. The reverse implication from integrality to membership tests against $H f(y)$ for $y\in\Lambda$ and uses reflection of integrality by $i$. These are derived consequences of the scalar extension argument in `HarrisKottwitzExtendedLattice`.
