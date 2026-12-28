# First derived inverse limits for the adelic comparison

`LimOneComparisonStatement` expresses the two directions of T. Kaletha,
*Global rigid inner forms and multiplicities of discrete automorphic
representations* (2018), §3.5, Lemma 3.5.3 (`lem:l1iso`), along the successor
arrows of an admissible exhaustive tower. Let $P_n$ be the finite band at
stage $n$, and let $T_n\to U_n$ be the point resolution of `AdelicComplex`.

`AdelicComplex.LevelOneCocycle` represents a degree-one hypercocycle by a
continuous crossed homomorphism $t:\Gamma\to T_n(\bar{\mathbb A})$ and an
element $u\in U_n(\bar{\mathbb A})$ with $\sigma u=f_n(t(\sigma))u$. These
are precisely the homogeneous equations of `AdelicComplex.Change` at one
stage. `Resolution.principalEmbed` is the map on $P_n$-points from
$\bar F$ to $\bar{\mathbb A}$ followed by the inclusion into $T_n$. On
cocycles the comparison map $j_n$ sends $z$ to
$(\operatorname{principalEmbed}\circ z,1)$.

For a sequence $e_n$ of degree-one cocycles, write
$\Delta(e)_n=e_n/\operatorname{down}(e_{n+1})$. For a countable tower of
abelian groups the cokernel of $\Delta$ computes $\varprojlim^1$.

- `LimOneInjectivityStatement`: if $j_n(\delta_n)=\Delta(e)_n$ for a sequence
  of adelic hypercocycles, then $\delta_n=\Delta(z)_n$ up to principal crossed
  homomorphisms, denoted by the parameters $p_n$ in the statement.
- `LimOneSurjectivityStatement`: each sequence $L_n$ of adelic hypercocycles
  can be written $L_n=j_n(z_n)\Delta(e)_n$.

In these formulas the adelic equalities are imposed on actual cocycles.
To see why this gives the cohomological comparison, an adelic equality
modulo coboundaries can be lifted to one on cocycles. Choose a degree-zero
parameter $a_n\in T_n(\bar{\mathbb A})$ for the discrepancy at each level.
The transition maps on the $T_n$-points are surjective, so one can solve
$r_n/\operatorname{down}(r_{n+1})=a_n$ recursively. Multiplying $e_n$ by
the total coboundary of $r_n$ absorbs the discrepancy, since total
coboundaries commute with transition. The global parameters $p_n$ in the
injectivity conclusion are not discarded.

The module states the comparison; its proved identities concern the
principal embeddings and their compatibility with the tower.
