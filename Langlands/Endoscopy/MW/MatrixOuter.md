# The pinned action of a matrix normalizer

`Langlands.Endoscopy.MW.MatrixOuterStatement` is a matrix lemma for the
pinned actions used by Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.1.5, p. 9, and I.3.3, p. 60.
There the conjugation action on a connected complex centralizer is
corrected by an inner automorphism to preserve a pinning. The lemma
treats the full matrix normalizer, so it applies before the choice of a
Weil section.

Fix a split pinning $p$ of an affine complex group $G$ and a closed
representation $R$ into $\mathrm{GL}_n$. Put $B=R(G(\mathbb C))$ and
let $N$ be its normalizer in $\mathrm{GL}_n(\mathbb C)$. There exists a
homomorphism $\pi$ from $N$ to the automorphisms of the based root datum
of $p$. Its image is finite, its kernel is open in the ordinary topology
of $N$, and $\pi$ is trivial on $B$. For $x\in N$ and a based
automorphism $a$, the equality $\pi(x)=a$ is equivalent to the existence
of $g\in G(\mathbb C)$ such that

$$
 R(\widehat a(y))=(R(g)x)R(y)(R(g)x)^{-1}
 \quad\text{for all }y\in G(\mathbb C),
$$

where $\widehat a$ is the pinned lift. This is the predicate `Implements`
from `Stabilization.Elliptic.QuasiSplitRealization.OuterAction` applied
to a representative of the coset $Bx$. In particular composition with a
continuous homomorphic section taking values in $N$ yields a finite,
locally constant action, independent of changes of the section by $B$.
