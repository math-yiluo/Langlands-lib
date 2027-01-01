# Arthur's measure across the two even orthogonal groups

`ArthurEvenMeasureStatement` compares the measures used in the same-Levi
integrals for the full and special even orthogonal groups. It is an internal
step in the regular comparison for AGIKMS §6.2, using the two root-vector
measures in `GenericIntertwining.EvenOrthogonalArthurMeasure`.

Fix the matrix model over a $p$-adic field, with form parameter $d$, and
use the same self-dual Haar measure on the field. Given the full parabolic
decompositions, take a standard flag $s$ and let $D$ be its full parabolic.
Let $E$ be the special parabolic for `stableFlag s` and let $j$ be inclusion
of the special orthogonal group. Take a lift $w$ normalizing the full Levi.
Assume its representative is special, or the flag has no wing, or the last
cut is $m$ in dimension $2m+2$.

There is $b\in M_D$ and a lift $v$ normalizing the special Levi such that
$j(v)=bw$ on representatives. Matrix inclusion induces a homeomorphism
$$
 (N_E\cap v^{-1}N_Ev)\backslash v^{-1}N_Ev
 \longrightarrow
 (N_D\cap w^{-1}N_Dw)\backslash w^{-1}N_Dw.
$$
It carries `evenOrthogonalArthurMeasure` to
`fullOrthogonalArthurMeasure`, including the factors attached to the binary
plane. The assertion concerns the original same-Levi quotient measures.
It leaves comparisons of the inducing extensions and line factors separate.
No assertion is made for an outside representative at a wing with last
cut different from $m$.
