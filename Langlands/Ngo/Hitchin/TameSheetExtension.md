# Recovering an integral loop from its character on one sheet

`NeutralKernel.Support.Disc.extend_of_sheet_units` proves the extension
criterion used by `tameBranchExtension`. It assumes that any integral unit
can be realized by a section of the restriction of units with that value at
the identity and value one outside $\langle h\rangle$.

## Detecting equality

Write $e$ for `loopCharacter` evaluated through the inclusion `B.inc` of the
neutral fixed group in the power $K$. This inclusion is fixed by every
element of $G$ by `inc_fixed`. If two loops have the same character,
evaluation on the dual basis recovers equality of their sheet coordinates
because the map from global sections to $F$ is injective. The test maps
into the open on which the cover is étale with transitive deck action, so
`UnitRestriction.fixed_ext` gives equality of the two induced points of $K$
on the test. Cancelling the epimorphism from the test to the puncture and
the monomorphism induced by `B.inc` gives equality of the loop points.
The equivalence `loopPoint` then gives `loopCharacter_injective`.

## Constructing the section

Let $z$ be the loop and $n=\operatorname{ord}(h)$. The rotation identities
of `loopRotation` imply that $e(z)$ is equivariant. It is tame neutral by
hypothesis. Since $s^n=1$ and $n$ is nonzero in $k$, `exists_tameNeutral_root`
from `TameNeutralRootProof` yields an equivariant tame neutral character $q$ with $q^n=e(z)$.
For each basis vector $b_i$ of the cocharacter lattice, take an integral
unit representing $q$ on the dual character $x_i$. Realize it by a supported
section $y_i$ and write $a_i(g)$ for the value of its loop on sheet $g$.
Rotation gives $a_i(hg)=\sigma(a_i(g))$.

Map $y_i$ through the column of $b_i$ and then the neutral norm. By
`loopCharacter_changeGroup`, `B.norm_inc`, `fixedNorm_inclusion` and the
column formula of `loopRotation`, its loop has character

$$
x\longmapsto\prod_g a_i(g)^{\langle x,\rho(g)b_i\rangle}.
$$

`branch_product` identifies the product of these characters with $q^n$.
By `targetLoop_sectionLoop` each factor belongs to the image of the
composite of restriction and $e$. This image is a subgroup, so it contains
$e(z)$. Injectivity of $e$ identifies $z$ with the restriction of the
resulting integral section.
