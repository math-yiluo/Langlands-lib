# Imaginary determinant twists of real Hilbert GL parameters

For a GL block of the real Levi in AGIKMS §1.7, `realTwist n s hs` uses
the character $g\mapsto |\det g|^s$ with $\operatorname{Re}s=0$.
`IsRealHilbertParameter.twist` proves that multiplying an irreducible
unitary Hilbert action by this character adds $s$ to the exponent of every
block in its Langlands list. The formula `realBlockComplexTwist` keeps
the parity of each real character and the weight of each induced block.
`IsBoundedReal.twist` gives preservation of boundedness.

The comparison is derived using `BlockChange.exists_map` and the real
standard modules in `RealStandardComplexTwist`. First,
`IsRealHilbertParameter.change` treats a general change with a supplied
equivalence $e$ of the compact-finite standard modules, respecting the
changed compact action and the derivative with its scalar shift.
The changed action is irreducible and unitary, so
`exists_irreducibleAdmissibleBlock` gives an infinitesimally equivalent
function block. If $A$ is the original nonzero standard intertwiner and
$m$ is the injection of function blocks, use $m A e^{-1}$ as the new
intertwiner. Injectivity gives nonvanishing. On vectors $e v$, the compact
and Lie identities follow from the corresponding identities for $m$ and
$e$, with the same extra scalar on both sides of the Lie identity.

For the determinant twist, the equivalence is multiplication by
$|\det|^s$ on the functions. Right translation by an orthogonal matrix
commutes with it, and `RealComplexTwist.twistEquiv_lie` computes the Lie
action. Rank is preserved, the positive weights stay positive, and the
real exponents are unchanged. This proves Langlands order as well as the
boundedness assertion.
