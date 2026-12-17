# Matrix models for tempered parameters

The conventions for the Langlands group and the matrix representation
conditions are those of AGIKMS, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, pp. 16 and 19–21.
Appendix D.1 and D.3, pp. 180–183, require the component group and an
endoscopic factorization attached to a semisimple centralizer element.
This module gives a matrix description of those inputs.

## Parameters

Use a realization of the Weil form of the L-group inside
$\mathrm{GL}_n(\mathbb C)\times W$ over the second projection, with
connected kernel. In applications one may record the Weil coordinate
alongside the matrix of a faithful representation of the L-group formed
with a finite splitting quotient. `MatrixLGroup.dual` is the kernel in
matrix coordinates. A `TemperedParameter` gives a homomorphism
from `Parameter.LSource k W` to this group. Its matrix coordinate is a
`Parameter.LRep` satisfying `TemperedL`. Thus on the Weil group it is
continuous with semisimple values and relatively compact image, and on
the Deligne factor it is algebraic. The projection to $W$ is prescribed.
In particular the projection of the subgroup to $W$ is surjective
whenever such a parameter is given.

`FiniteParameter F` uses the local Weil group for an algebraic closure
of the characteristic-zero nonarchimedean local field $F$ and includes
the Deligne $\mathrm{SL}_2$. `RealParameter` and `ComplexParameter` use
the real and complex Weil groups with no Deligne factor.

## Components and factorization

Write $D$ for the dual group and $C$ for the centralizer of the parameter
in $D$. `Components` supplies a surjective homomorphism from $C$ to a
group $S$ with kernel

$$
C^\circ\bigl(C\cap Z(D)\bigr).
$$

Indeed the field `kernel` asks that $xy^{-1}$ commute with every element
of $D$ for some $y$ in the identity component of $C$. Membership in
$C\cap Z(D)$ is the fixed-center condition because the parameter projects onto
Weil and inner conjugation acts trivially on the center. For complex
reductive groups this presents the component quotient of p. 21. Packet
labelings require $S$ to be finite.

For $x\in C$, `endoscopicDual` is the identity component of the
centralizer of $x$ in $D$. `Proper` means this is a proper subset of
$D$. `Factorization` requires semisimplicity of $x$, another tempered
parameter and a continuous injective homomorphism of L-groups over
Weil. Its image on the dual group must be `endoscopicDual`, and its
composition with the factored parameter must be the original parameter
on the full Langlands group.

These are the matrix conditions used in the character argument. They
do not construct the dual root datum of a given rational group, choose
a splitting, establish existence of endoscopic data or assert that every
abstract subgroup of this form is a reductive L-group.
