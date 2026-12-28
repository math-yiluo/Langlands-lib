# The block sign on an endoscopic partition

Arthur, *The Endoscopic Classification of Representations*, Lemma 4.4.1
(p. 196), relates the sign of a lift to the ambient character evaluated
at the translate of its component by the Arthur element. In §4.6,
(4.6.4) on p. 216, only constituents on which that element acts by
$-1$ enter the sign character. The sign occurs in the decomposition
following (7.4.7) on p. 418 and in Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, (8.4.2) on p. 238.

`LateSplitSignStatement` is a finite version for the [block root-number
formula](../GlobalPacket/Epsilon.md). Let $a_i$ be $1$ for even Arthur
length $d_i$ and $0$ otherwise. Let $t$ be any binary vector representing
$x$ in the [component subgroup](LateExtraction.md). Write $w_{ij}$ for
the parity of the pair sign raised to $\min(d_i,d_j)$, with $w_{ii}=0$.
The sum of the two internal parities is

$$b(t)=\sum_i \sum_{j\, :\,t_j=t_i} a_i w_{ij}\quad\text{in }\mathbf F_2.$$

This uses the weights of the original blocks for pairs within either
part. An empty part contributes zero. Given symmetry and square one on
pairs of distinct indices, and `Late.OddPairs`, the conclusion is

$$(-1)^{b(t)}=\epsilon(s_\psi+x).$$

Here $s_\psi$ is [the Arthur element](LateArthurShift.md) in the same
subgroup, including the determinant restriction where applicable. It
follows in particular that the sign is independent of the representative.

`Late.OddPairs` requires global pair root number $+1$ for two distinct
indices of odd lengths. It is an additional sufficient arithmetic
hypothesis on the supplied pair factors. Identifying the ambient and
internal formulas with the adjoint characters, including any twists in
the endoscopic embeddings, and proving the arithmetic hypothesis are
separate from this calculation. The statement does not require a
classification of the local members of the ambient packet.
