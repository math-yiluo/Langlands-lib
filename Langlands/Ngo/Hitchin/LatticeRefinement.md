# Refining the local lattice so that gluing descends

In the proof of Proposition 4.15.1 in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), p. 85, the lifted lattice
is shrunk by finite index to act trivially on the global Picard factor.
`LatticeReduction.refineGluing` implements this step for a homomorphism
$f:G\to E$ of commutative group schemes over a finite field $k$. The
intended target is a framed Picard group. The construction starts with
simultaneous represented quotients $G\to Q$, $X\to Y$ by a lattice
$\Lambda$ in $G$, as in `LatticeReduction`.

Assume $G$ and $X$ are locally of finite type, the geometric component
group of $G$ is finitely generated, the action on $X$ has quasi-compact
geometric stabilizers, and $Q,Y,E$ are of finite type. The construction
uses exactly the subgroup
\[
 A=\Lambda(\bar k)\cap\ker(G(\bar k)\longrightarrow E(\bar k))
\]
inside the geometric points of $G$. It is stable under geometric Frobenius
because the lattice is stable and $f$ commutes with Frobenius. Every
geometric point of $E$ has finite order. Indeed, `pointComponents` gives
finiteness of the component group and `neutralPoint` gives torsion for
points mapping to the identity component class. Consequently every lattice
element has a positive power in $A$.

`Counting.fullRankRefinement` now supplies the finite-index sublattice
and new represented quotients $G\to Q'$, $X\to Y'$ with the same original
action. Triviality on its geometric points gives triviality of the composite
of the étale sublattice with $f$ as a morphism. Thus `GluingRefinement.gluing`
is defined on $Q'$ and `project_gluing` recovers $f$ by composition.
Uniqueness of the descended action identifies the action supplied by the
refinement theorem with the one used by `LatticeReduction`.

`GluingRefinement` retains the commuting comparison maps $Q'\to Q$ and
$Y'\to Y$. Both are finite étale surjections. The latter is equivariant
and is a torsor under the kernel of the former, with the fibre criterion
on arbitrary test schemes. In particular properness and reducedness pass
from $Y$ to $Y'$, and affineness and smoothness pass from $Q$ to $Q'$.
The existence of the initial quotients, a common finite field of definition
and the framed gluing homomorphism are separate geometric inputs.
