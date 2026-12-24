# A real coordinate piece of the face integral

`FaceChart` records the data needed on one relatively compact region after the changes of variables in J. Arthur, *The local behaviour of weighted orbital integrals* (1988), pp. 247–254, (5.3)–(5.7) and (6.1)–(6.4). It separates the variable in the corrected weight from the compact auxiliary integrations. This is an analytic model for pieces of the reduced integral. Its construction for any given orbit, the changes of measure, and the decomposition into such pieces require separate geometric arguments.

The perturbation $H$ varies in an open neighborhood of zero in the real logarithmic coordinates. The variable $x$ belongs to a measurable subset $U$ of a compact set $K$ in the real coordinate space $V$, with additive Haar measure $dx$. The variable $t$ belongs to a compact space with a finite Borel measure $dt$. `FaceChart.measure` is the product of the restriction of $dx$ to $U$ with $dt$.

For regular $H$, `representative` supplies the group argument $g(H,x)$ of the **original** weight in the specified face $Q$. Off the zeros of the $W_i(H,x)$ the corrected heights of $g(H,x)$, after a common translation, have the form
$$
\sum_i \log\|W_i(H,x)\|\,b_{S,i}
$$
for chambers $S$ inside $Q$. The $W_i$ vary continuously, are individually nonzero as functions of $x$ at every parameter, and have a common line degree bound. This vector form allows evaluation on a regular spectral line as in (5.7). The representative itself need not have a limit at zero.

In `FaceChart.integral`, the weight multiplies a continuous amplitude $A(H,x,t)$ and the test evaluated at a continuous group point $q(H,x,t)$. Thus for regular $H$ in the neighborhood the expression is
$$
\int_{U\times T} w_Q(H,g(H,x))\,A(H,x,t)\,f(q(H,x,t))\,dx\,dt.
$$
Here $w_Q$ denotes `arthurFaceWeight`. The amplitude can carry the continuous factors from the discriminant, Jacobian, character and auxiliary weights. `limitPoint` is $q(0,x,t)$. The definition uses zero outside the neighborhood. Its value on singular parameters is not used to define the regular limit.
