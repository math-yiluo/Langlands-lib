# Retaining the prescribed coordinates of a rational norm

Arthur, *A stable trace formula III*, §8, Lemma 8.1, p. 118, imposes
boundedness outside the distinguished set at places which do not split
completely. For the choice of auxiliary regular points on pp. 122–123,
the following elementary construction keeps track of these extra
conditions on an idèle tensor norm.

Take a finite Galois extension $E/F$ of number fields with group $G$, an
integral $G$-module $D$, and finite sets $V,S$ of finite places of $F,E$
respectively, with $S$ lying over $V$. Write $J_E$ for the idèles,
$N$ for the sum over $G$ in each tensor representation and $j$ for the
principal embedding on invariant tensors. Let
$b:(J_E\otimes D)^G\to R$ be a homomorphism to an abelian group.
`TorusNorm.Supported S b` says that $b(N(x\otimes d))=0$ for every $d$
when $x$ is one at infinity and at every member of $S$.

`TorusTruncationStatement` asserts that for every $y\in E^\times\otimes D$
there is a $z\in J_E\otimes D$ such that

$$b(Nz)=b(j(Ny)),\qquad \mathrm{outsideValues}_{D,V}(Nz)=0.$$

The second equality is the simultaneous vanishing of cocharacter-valued
valuations above places outside $V$ which do not split completely.
Indeed, one can replace all finite idèle coordinates off $S$ by one
before taking norms. Even after conjugation the resulting finite support
lies over $V$. The conclusion imposes no principality condition on $z$.
