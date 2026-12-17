# Integral spectrum of a normalized compact generator

Write $K$ for the compact generator of a normalized real root triple.
`compactRotation` is the one-parameter subgroup with tangent $K$.
At time $\pi/2$ it gives the chosen reflection representative. Its square
is the coroot sign and the sign squares to one by `reflection_sq` and
`sign_sq` of `VoganCorootSigns`. Thus the rotation returns to one at
$2\pi$.

If $iK$ has eigenvalue $a$ on a compact type, the corresponding eigenvalue
of $K$ is $-ia$. The formula `action_of_eigen` at the period and cancellation
of a nonzero eigenvector give $\exp(-2\pi ia)=1$. The kernel of the complex
exponential therefore gives `integral_eigenvalue`.

Suppose the pair is minimal, the restricted root is reduced and the compact
type satisfies `MeetsGradingBound` at universes zero. With a compact fixed
vector in the root space, `eigen_re_bound` restricts the integer to
$0,1,-1$. Without such a vector, `differential_zero_of_no_fixed` annihilates
$K$ itself. This proves `spectrum_of_grading` in both cases.

For theta-stable data, `fine_of_fixed_lift` now reduces fineness to the
implication from a compact fixed vector to a real root lift for every
reduced root. Indeed the spectrum test holds throughout, and the implication
allows the vanishing theorem to apply whenever no such lift exists. This is
an internal reduction using the two tests in `IsFineCompactType`.
