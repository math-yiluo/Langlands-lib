# Arithmetic action on the Picard component sequence

`Langlands.Ngo.Local.PicardComponentActionStatement` gives the group
action determined by the formulas in `PicardComponentNaturalityStatement`.
The motivation is the description by cocharacters and its dual in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.9, pp. 49–53, and the
use of Frobenius on the local Picard sequence in §8.2.7, p. 147.

Let $\Gamma$ be a group with a topology, $I$ a normal subgroup and $F$
an element such that the union of $F^n I$ for $n\geq 0$ is dense. This
is the density hypothesis of `Langlands.Ngo.Counting.IsFrobeniusLift`.
Let $\rho$ be an integral representation on $M$ with locally constant
orbit maps. Take surjective homomorphisms
$$M \xrightarrow{d} X \xrightarrow{g} Y$$
of abelian groups, writing $M$ multiplicatively at the source of $d$.
Suppose $d$ is invariant under $I$ and automorphisms $U,V$ of $X,Y$
satisfy $Ud=d\rho(F)$ and $Vg=gU$.

There is a unique pair of actions of $\Gamma/I$ on $X,Y$ for which
$d$ and $gd$ carry the given action on $M$ to these actions. Their
orbit maps are locally constant for the quotient topology. The class
of $F$ acts by $U,V$, and $g$ is equivariant. A character on either
group with values in any abelian group is fixed by the corresponding
Frobenius automorphism if and only if its pullback to $M$ is invariant
under all of $\Gamma$.

In the application, $M$ is the cocharacter lattice, $d$ projects to
inertia coinvariants followed by the inverse component isomorphism for
the neutral model, and $g$ passes to components for the full model.
The Frobenius formulas are inputs. The result uses density to extend
them to all arithmetic elements, without requiring a separate family
of lifts acting on cameral points.
