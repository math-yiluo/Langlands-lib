# General linear blocks and the split central character at minus one

`ClassicalGLBlocksStatement` gives a criterion for the central action in
`PadicClassicalStatement`. It implements the use of the general linear
local Langlands correspondence in AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix A.6, proof of Lemma A.6.1, pp. 153–155. The specialization to
$-1$ allows either orientation of a signed block.

Let a frame realize the Levi $L$ in a group, with split central
cocharacters evaluated over a field $B$. Fix a representation $\pi$ of
the realized Levi on $V$ and a dual torus value $\tau$ on the absolute
cocharacter lattice. For each coordinate nonzero on the split centre,
let $y$ be its signed block as in `ClassicalCentralBlocksStatement`.
Assume that an element $m$ reads in the frame as the diagonal matrix
$y(-1)$ and that the following data exist for this block.

* There is a p-adic field $F$ and a full general linear correspondence
  $c$ over $F$. The field may depend on the block. For example, a
  restriction of scalars can use the extension field. The common residue
  characteristic is fixed. The comparison with the group over $B$ is
  through the block homomorphisms below.
* The vectors in `GLBlocks.generators` span $V$. Such a vector is the
  image of a vector of an actual irreducible admissible smooth
  $\mathrm{GL}_s(F)$ representation $A$ under a linear intertwiner into
  the restriction of $\pi$ along a homomorphism sending $-I_s$ to $m$.
  The class of $A$ is the image of a matrix parameter $\phi$ under
  `GLNormalization.onLClasses` for the Artin normalization of $c$.
  The rank, homomorphism, representation, parameter and intertwiner may
  vary among generators.
* For each such witness there is an element $w$ of the local Weil group
  with image $-1$ under a reciprocity candidate. The matrix $\phi(w,1)$
  carries coordinates $y$ or $-y$ for $\tau$. The inductive relation
  `GLBlocks.Coordinates` assigns $\sum_j\xi_j$ to an upper triangular
  matrix with entries $\tau(\xi_j)$ on the diagonal. Conjugation
  preserves this label, products add labels and inversion negates them.
  This permits independently triangularized factors.

Then for every split central cocharacter $x$ and every $v\in V$,
$\pi(x(-1))v=\tau(x)v$. This criterion leaves the existence of the
full correspondence, the block realizations, the spanning property and
the indicated coordinate decompositions as hypotheses.
