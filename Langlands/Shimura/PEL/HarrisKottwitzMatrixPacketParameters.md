# Integral coefficient parameters of the Harris matrix packet

`harrisMatrixPacketParameters` proves `HarrisMatrixPacketParametersStatement`.
Assume \(3\le n\) or that there is a real place other than the distinguished
one. Every real multiplier is positive in this range, so the slice
\(\nu^2=1\) is the multiplier-one group used in the signature matrix chart.
Assume that the complexified coefficient \(\mathbb C\otimes_L W\) is
irreducible with central character \(\chi\) on the full real similitude
group. Its dual highest weight \(w_i\) at each real place \(i\) is weakly
decreasing and integral. The half-sum shift \(w_i(p)+(n-1)/2-p\) is strictly
decreasing.

On the central circle at place \(i\), the transported inverse central
character is \(t\mapsto t^{\sum_p w_i(p)}\). The inverse matrix chart
lifts a scalar-circle point to a central real point of multiplier one.
The evaluation of the coefficient's inverse character at this point
gives the stated exponent.

On the compact-finite space of each matrix packet member, the centre of
the enveloping algebra of the reversed \(i\)-th matrix factor acts by
`VermaShifted.character` for the weight \(p\mapsto w_i(p.\mathrm{rev})\).
The scalar agrees with the action on the nonzero dual highest-weight
vector because the two representations share a placewise infinitesimal
character. The same choice of weights works for every measure and every
member at the given coefficient and character.

The character requirements arise from the packet specified in Section 1
of Kottwitz, *On the \(\lambda\)-adic representations associated to
some simple Shimura varieties* (1992), printed pp. 655 and 657
(PDF pp. 3 and 5). The integral weights and their scalar evaluations come
from `HarrisKottwitzDualIntegralWeight` and
`HarrisKottwitzDualInfinitesimalParameters`.
