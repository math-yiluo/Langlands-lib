# Choosing the root data on the field and Weil sides

`Weil.Auxiliary.characters` constructs the $a$-data and both forms of χ-data used
in [ChoiceExistenceProof](ChoiceExistenceProof.md). The conditions are those of
[Toral](Toral.md) and [Relative](Relative.md), following Langlands and Shelstad,
*On the definition of transfer factors*, §§2–3. The construction of the quadratic
character below uses torus duality and the change of $a$-data cocycle.

## A character with the prescribed norm kernel

Let $\alpha$ be a symmetric root. Write $E$ for the fixed field of its stabilizer
and $B$ for the fixed field of the stabilizer of $\{\alpha,-\alpha\}$. Choose a
positive member of each opposite pair in the orbit using a linear order. Realize
the signed permutation lattice, with vectors $v_{-x}=-v_x$, as the cocharacters of
an auxiliary torus $S$. The open kernel needed here follows for the original torus
from `torusLatticeGaloisContinuity`.

For $u\in B^\times$ the rule $b_u(\sigma\alpha)=\sigma(u)$ is well defined,
even and equivariant. Together with $v_x$ it gives a `Family`. Its change class
defines a homomorphism
$$
 B^\times\longrightarrow H^1(F,S),\qquad u\longmapsto [z(b_u)].
$$
Multiplicativity follows factor by factor in the product over changes of sign.
The two implications `norm_of_trivial` and `class_eq_one_of_norm` identify its
kernel exactly with the norms from $E$. By `torusDuality`, the target identifies
with the torsion in the cocharacter coinvariants. The signed orbit has at most one
nonzero coinvariant by `Gauge.coinvariant`. Thus the function sending the identity
class to $1$ and every other class to $-1$ is a character. Compose and extend
algebraically along $B^\times\hookrightarrow K^\times$ by divisibility of
$\mathbb C^\times$. This proves `orbit_character`. Only values on the appropriate
field subgroups enter the χ-data laws. No continuity of this extension is claimed.

## Transport and evaluation

Choose an automorphism $\tau$ sending $\alpha$ to $-\alpha$. For $y\in E^\times$,
$y\tau(y)$ is a norm, so $\chi(\tau(y))=\chi(y)^{-1}$. The root stabilizer is
open and closed. The fixed field correspondence therefore gives $x\in E$ moved by
$\tau$, and $\tau(x)-x$ is a nonzero element negated by every automorphism sending
$\alpha$ to $-\alpha$. These two identities give the opposite-root laws after
transport from a representative of each symmetric orbit. On asymmetric orbits use
trivial characters and assign $1,-1$ to the two orbits in the order chosen on the
orbit space. `field_data` verifies equivariance and both sign laws.

Finally, on the stabilizer $W_\alpha$ use exactly
$\psi_\alpha(w)=\chi_\alpha(\mathrm{art}(W_\alpha,w))$. Identifying the stabilizer
in the cover datum with `plusStabilizer` gives multiplicativity and conjugation
from the Artin family. Opposite roots have the same stabilizer. For an element
interchanging the roots, the transfer condition gives a pair-field element which
is not a norm, hence the required value $-1$.
