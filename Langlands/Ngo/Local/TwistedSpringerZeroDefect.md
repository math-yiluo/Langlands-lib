# Zero-dimensional affine Springer fibres on a twisted geometric disc

`Langlands.Ngo.Local.TwistedSpringerZeroDefectStatement` gives Ngô's
Corollary 3.7.2 in *Le lemme fondamental pour les algèbres de Lie*,
p. 47, for a twisted Kostant pair. It also relates the vanishing to the
invariant in Proposition 3.7.5 and includes the equivariant description
from Lemma 3.3.1, p. 42.

Fix a split pinning over a finite field $k$ in good characteristic
as in §1.1 and the opening of §3 (pp. 8, 38). Thus the characteristic
exceeds $2h$, where $h$ is one plus the greatest root height for a
nonempty root system and zero for a torus. Take a twisted Kostant pair
and a disc with residue field $L$ algebraically closed and algebraic
over $k$. The parameter is regular semisimple on the punctured disc.

In the frame `ρ.discFrame r`, this gives a generically regular semisimple
split parameter $d$ whose cameral algebra is finite over $L[[t]]$. Write
$\delta$ for the dimension of its Lie defect. The twisted affine Springer
fibre has a presentation by projective stages of finite type, and the
local Picard functor admits a presentation by stages of finite type.
For any presentations $M$ of the fibre and $N$ of the Picard functor,
$$
\dim M=0\quad\Longleftrightarrow\quad\delta=0
\quad\Longleftrightarrow\quad\dim N=0.
$$

In this case the regular inclusion is bijective on all affine tests
over $L$, including nonreduced tests. Its complement has dimension
$\bot$ in `complementDimension`. There is a natural isomorphism from the
underlying local Picard functor to the entire fibre which intertwines
multiplication with the given action. The assertion combines the split
zero-defect criterion with the identification of regular inclusions in
a disc frame. It requires no hypothesis on strict dimension drop.
