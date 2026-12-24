# Characters on invariant tensors and the norm of a cocharacter

The regular points used in Arthur, *A stable trace formula III*, §8,
Lemma 8.1 and the argument after (8.7), pp. 118 and 122–123, motivate
this auxiliary calculation. For a torus split by $E/K$, the lattice
factor is the cocharacter lattice and the forms of interest are the
restrictions of roots. The calculation works directly with modules and
does not identify a particular algebraic torus or root system.

Use the topological field hypotheses of `RegularNormCharactersStatement`
with both fields in the same universe. Identify the finite group of
$K$-automorphisms of $E$ with $G$ via $m$. Let $M,D$ be integral
$G$-modules, with $q$ identifying $M$ equivariantly with $E^\times$
via $m$. Write $t:(M\otimes D)^G\simeq T$ for additive coordinates.
All tensor products are over the integers, lifted to the universe of $G$.

`TorusNorm.pairTensor` applies $q$ on the first factor and an integral
linear form $\varphi$ on the second. Restricting to the invariants and
using $t^{-1}$ gives `TorusNorm.tensorCharacter`, denoted by $\chi_\varphi$.
For $d\in D$ and $x\in E^\times$ set

$$P_d(x)=t\big(N(q^{-1}(x)\otimes d)\big),\qquad N=\sum_{g\in G}g.$$

This is `TorusNorm.normPoint`. `RegularNormTensorStatement` asserts

$$\chi_\varphi(P_d(x))=\prod_{\sigma\in\operatorname{Aut}_K(E)}
\sigma(x)^{\varphi(m(\sigma)d)}.$$

Indeed each term in the norm acts diagonally. For a finite family of
nonzero forms, suppose $T$ is a topological abelian group, the associated
characters are continuous and each $P_d$ is continuous at one. Then the
common complement of the character kernels is open, dense and stable
under negation. It contains $t(Ny)$ for some tensor $y$. For this last
assertion the same character test applies inside the norm image with its
subspace topology, since each $P_d$ lands there.
