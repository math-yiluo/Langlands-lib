# Integral line stabilizers

`IntegralLinearEmbedding.exists_line_of_pid` works over a principal ideal
domain $R$. Let $G$ be a flat affine group of finite type over $R$, and
$i:H\to G$ a closed subgroup with $H$ flat over $R$. There is a matrix
representation of $G$ on a finite free module of positive rank, with a basis
vector $v$ such that for every $R$-scheme $T$ and $g\in G(T)$,

$$g\in i(H(T)) \quad\Longleftrightarrow\quad
  \rho(g)v=u v\text{ for some }u\in\Gamma(T,\mathcal O_T)^\times.$$

This is the line construction used in the proof of Proposition 1.3 of
Pappas and Rapoport, *Twisted loop groups and their affine flag varieties*,
Advances in Mathematics 219 (2008), pp. 124–126. The proof adapts the field
argument of `Chevalley.ActualLineStabilizer` to a PID. It makes no
faithfulness claim about the exterior power representation.

Write $q:B\to C$ for restriction of coordinate functions. Take a finite
subcomodule $V\subset B$ containing a set of ideal generators of $\ker q$
using `finiteSubcomodule_spec`. The image of $V$ in $C$ is finitely
generated and torsion-free, hence free. Splitting the surjection onto this
image gives a basis of $V$ beginning with a basis of $W=\ker(q|_V)$.

Write $\Delta(b_j)=\sum_i b_i\otimes m_{ij}$ in this basis. For $b_j\in W$,
comultiplication on $C$ gives $\sum_i q(b_i)\otimes q(m_{ij})=0$. By flatness
of $C$ the sum $\sum_i b_i\otimes q(m_{ij})$ comes from $W\otimes_R C$.
Applying each complementary coordinate to the first factor shows that the
lower left block of $q(m)$ vanishes. This identity specializes to every
point of $H$, even over a nonflat algebra. Conversely, if the block vanishes
under $f:B\to A$, apply the counit in the first factor to recover $f(b_j)=0$
for every selected vector. Indeed the counit vanishes on $W$ because it
factors through $q$. Thus $f$ kills the ideal generators and factors through
$C$.

The block criterion is preservation of the selected coordinate summand.
`Chevalley.exteriorGL_basisLine_iff` turns it into stabilization of its
exterior line with unit multiplier. The argument applies to global sections
of arbitrary test schemes by affine corepresentability. Transporting along
the chosen affine models and reindexing the exterior basis gives the result.
