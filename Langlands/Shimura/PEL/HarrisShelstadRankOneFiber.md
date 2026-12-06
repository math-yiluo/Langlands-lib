# The Lebesgue fiber measures of the rank-one discriminants

On \(\mathbb R\times\mathbb C\), consider \(q_\epsilon(x,z)=x^2+\epsilon|z|^2\)
for \(\epsilon=\pm1\). These are the quadratic forms on the traceless
coordinates of the definite and signature \((1,1)\) unitary blocks. On
the level \(q_\epsilon=s\), a point with positive radius has polar
coordinates \((x,\theta)\) with radius \(\sqrt{\epsilon(s-x^2)}\).
`rankOneFiberMeasure` is the pushforward of \(\tfrac12\,dx\,d\theta\)
on this domain with \(-\pi<\theta<\pi\).

`harrisShelstadRankOneFiber` integrates any nonnegative measurable
function against Lebesgue measure by first integrating against these
fiber measures and then integrating the level \(s\) against Lebesgue
measure. The proof uses complex polar coordinates, followed at each
fixed \(x\) by the change of variable \(s=x^2+\epsilon r^2\) on \(r>0\).
Its absolute derivative \(2r\) cancels the factor \(r\) in the polar
Jacobian and gives the factor \(\tfrac12\). Tonelli's theorem puts
the level integral on the outside.
