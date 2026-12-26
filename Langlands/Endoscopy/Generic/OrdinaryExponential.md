# Ordinary orbital descent on a local exponential chart

`OrdinaryExponentialStatement` specializes `OrdinaryRowsStatement` to a
neighborhood of zero on which a chart $e:X\to H$ is given by the exponential
in a finite-dimensional algebra over a characteristic-zero nonarchimedean
local field $F$. The group embeds algebraically into the units by $\rho$.
The image contains all isometries sufficiently near one for a continuous
anti-involution $\sigma$. The continuous injection $i:X\to A$ takes zero to
zero, has skew image and intertwines the action with conjugation. The equality
$\rho(e(v))=\exp(i(v))$ need only hold near zero.

There is a single smaller chart $f$ around zero and one, agreeing with $e$
on its source, on which the transporter equations agree. Take a normalized
identity-twist datum $T$ whose representatives have separable image under
$\rho$. For each $t\in F^\times$ and index $\gamma$, the Lie row $R(t,\gamma)$
contains precisely the classes hitting $f$, with points rescaled by $t^{-2}$.
The group classes satisfy `InChartAt` on $f$, have the given factors, and
recover the original individual orbital integrals on every test. On tests
supported in the target of $f$ their sum gives `ordinarySum`.

For the projected ordinary endpoint of `PrincipalRowTransferStatement`, suppose
$SO_\gamma(\pi b)$ is this sum for tests supported in the smaller target.
If $\dim_F X=d+r$, $t_n\to 0$, and $M_n\phi$ eventually transports the regular
square dilation of $\phi$ along the **original** chart, then eventually,
simultaneously for all $\gamma$,

$$
 SO_\gamma(\pi(M_n\phi)) =
 ((\operatorname{dilationRadius}(t_n)^2)^r)^{-1} R(t_n,\gamma)(\phi).
$$

The local result uses exponential conjugacy, separability of the Lie argument
recovered from the exponential, and closedness of skew orbits. It assumes the
local description of the projected distribution by the weighted sum. It does
not identify which weights and measures realize a particular stable distribution.
