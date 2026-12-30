# From a proper standard parabolic to a positive weight

`parabolicEigenvalue` argues by contradiction. Choose a simple root
$\alpha$ omitted from the given subset, and use `standardCocharacter`
to obtain a standard cocharacter $\zeta$. Its pairing with $\alpha$
is a strictly positive integer $m$. The $\alpha$-space is nonzero by
the definition of relative roots. By
`weightSpace_le_weightSpace_cocharacter` it is contained in the
$m$-weight space of the composite cocharacter in $G$.

Let $H$ be the tangent vector of this cocharacter. By
`Lie.lie_cocharacterLieVector_of_mem_weightSpace` each weight space
of integral weight $n$ is contained in the $n$-eigenspace of
$\operatorname{ad}H$. The dual-number parabolic criterion `dynamicLie`
therefore puts $X$ in the sum of the nonnegative integral eigenspaces,
and $m$ is an eigenvalue. The theorem `grading` gives a rational
element commuting with $X$ whose adjoint action has a positive
integral eigenvalue. This contradicts `HasEllipticSpectrum X` since
$k$ has characteristic zero.
