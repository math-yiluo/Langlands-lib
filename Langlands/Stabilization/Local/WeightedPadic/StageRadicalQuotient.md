# The radical quotient in induction by stages

`StageRadicalQuotientStatement` concerns rational Levi charts over a
nonarchimedean local field of characteristic zero. Let $L,L'$ have common
Levi $M$ in $X$, and refine both by the same Levi chart $Q$ for $N$ in
$M$. Write $P,P'$ for the two composites. Assume `CommonLevi` for both
pairs, including agreement of their respective compact pictures, and
`SameComposite` and `RadicalProduct` for both refinements.

The inclusion of $U_{L'}$ in $U_{P'}$ induces a homeomorphism
$$
j:(U_L\cap U_{L'})\backslash U_{L'}\longrightarrow
   (U_P\cap U_{P'})\backslash U_{P'}.
$$
For any two `RadicalMeasure` choices on the respective sides, there is a
real $c>0$ with $j_*\nu=c\nu'$. The normalization may depend on both choices.

This is an internal geometric comparison for standard intertwining integrals.
The product coordinates of `CompositeRadicalStatement` single out a common
inner radical that disappears in the quotient. The measure comparison comes
from uniqueness of right invariant measures up to scale on the outer quotient.
