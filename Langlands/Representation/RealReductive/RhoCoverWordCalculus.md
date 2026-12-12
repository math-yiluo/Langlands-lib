# Exponential coordinates and completion on the ρ-cover

For connected real points, a θ-stable Cartan and a positive system as in
`rhoCoverExp`, the internal parametrization `rhoCoverParam` sends $Y$ in the
Lie algebra of the identity component of the Cartan to
$p_x(Y)=x\widetilde{\exp}(Y)$ on the cover. This packages the curve from
`rhoCoverCurve` with its membership proof. The exponential addition law gives
$p_x(0)=x$ and $p_x(Y+Z)=p_{p_x(Y)}(Z)$.

The definition of `IsRhoCoverSmoothOn` therefore amounts to smoothness of the
pullbacks at zero for every base point in the set. Translating the source
coordinates gives smoothness at the other points of its preimage. The addition
law also identifies each lifted derivative with the line derivative of the
pullback, hence with the Fréchet derivative evaluated in that direction at
points of differentiability. On an open set $U$, induction gives smooth
pullbacks for every word derivative. The derivatives depend only on the
restriction to $U$ because each curve stays in $U$ near zero. The formula for
subtraction follows by induction from the Fréchet derivative of a difference.

`exists_rhoCoverSmooth_limit` gives the completion property needed for
approximation by compact tests. Suppose a sequence of complex functions is
smooth on $U$ and uniformly Cauchy there for every word derivative, including
the empty word. Completeness of the complex numbers gives pointwise limits
$g_w$ and the uniform Cauchy property makes convergence uniform for each word.
Pull back by $p_x$ and apply `smooth_word_limits_of_uniform` on the open
preimage of $U$. This gives smoothness of $g_{[]}$ in the lifted sense and
the derivative identities in the parameters. Induct on the word and use these
identities at zero, together with locality, to identify $g_w$ on $U$ with the
word derivative of $g_{[]}$. Values outside $U$ are immaterial.
