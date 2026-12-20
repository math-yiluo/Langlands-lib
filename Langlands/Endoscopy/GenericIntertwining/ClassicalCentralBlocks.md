# Testing a split central character on signed coordinate blocks

`ClassicalCentralBlocksStatement` reduces the split central character
comparison in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Appendix A.6, proof of
Lemma A.6.1, pp. 153–154, to individual cocharacters. It applies to the
`ClassicalTits.Levi` lattice in all four classical types.

## The signed blocks

Write $X=L.\mathrm{splitCenter}\subseteq\mathbb Z^n$ and let $f_i$ be
evaluation at coordinate $i$ on $X$. Define the vector
$$
 b_i(j) = \mathbf 1_{f_j=f_i}-\mathbf 1_{f_j=-f_i}.
$$
The equalities are of functions on the entire lattice. A zero coordinate
function gives the zero vector. Coordinates forced equal on the centre
share a block, and those forced opposite receive opposite signs. Thus the
construction accounts for relations such as negative reversal on a
unitary torus. It retains any free coordinate of a split binary special
orthogonal factor.

Each $b_i$ belongs to $X$, and every additive subgroup of $\mathbb Z^n$
containing all the $b_i$ contains $X$. This generation assertion is
integral and does not require a choice of representatives for the blocks.

## The comparison

Fix a field $B$, a splitting field extension $K/B$, a frame realizing the
Levi, a unit $t\in B^\times$, a homomorphism $τ:\mathbb Z^n\to\mathbb C^\times$
and a complex representation $π$ of the Levi. For each $i$ with $f_i\ne0$
suppose one has a Levi element whose matrix in the frame is the diagonal
matrix `torus` of $b_i$ at the image of $t$, and whose action is the scalar
$τ(b_i)$. Then every $y\in X$ satisfies
$$
 π(\operatorname{eval}(y,t))v=τ(y)v.
$$
At $t=-1$ this gives the central-action input of `PadicClassicalStatement`
when $τ$ is the torus evaluation of the parameter. The result requires the
individual scalar comparisons, for example from a description of the
inducing representation and a central character theorem for its factors.
It does not assert that every connected central element is central in a
disconnected Levi.
