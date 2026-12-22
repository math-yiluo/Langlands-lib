# The regular transfer has a constant germ at every point

Consider the signed orbital difference of Kaletha, *Lectures on the Stable
Trace Formula with Emphasis on SL₂*, pp. 58–59, (2.5.1), in the
[regular transfer convention](RegularTransfer.md). Write $w=a+b\eta$ with
$b\ne0$, take $u$ a nonnorm and assume `LocalClasses d`. For a unit $i$,
`fixedEntryOrbit` is
$$
 B_i(w)=v(b)\,O_\mu(f,\operatorname{scaled}(w,i/b)).
$$
The representative has upper-right entry $i$. Its class sign equals
$\kappa(i)\kappa(b)$ by multiplicativity and quadraticity. Thus the ordered
pair for $i=1,u$ agrees with the original pair of classes when $\kappa(b)=1$
and reverses it otherwise. Using invariance of the group integral under
conjugacy, `fixedEntry_difference` absorbs the sign $\kappa(b)$. Separating
the square in $v(4db^2)$ then gives `regularTransfer_fixedEntry`,
$$
 \kappa(t)L\sqrt{v(4d)}\,(B_1(w)-B_u(w))/dt(T).
$$
Here $L$ is a complex scalar and $t$ the pinning parameter. The formula uses
Haar measure $\mu$ on the group and the same division convention as
`regularTransfer` for the torus measure $dt$.

For `regularTransfer_germ` the field is nontrivially normed, proper and of
characteristic zero. The absolute value $v$ is continuous, nonarchimedean
and agrees with the additive Haar modulus on units. For each Schwartz–Bruhat
input and every torus point $z$, there is a constant $c$ such that all
**regular** $w$ sufficiently near $z$ have transfer $c$. Indeed, replace the
input by one [supported in the upper-right chart](ChartReduction.md) with
the same transfer. The trace is continuous, so the uniform substitution of
[the trace of $z$](TraceChart.md) applies near $z$. By the
[rescaled orbit comparison](ScaledOrbit.md), each $B_i$ is constant on
regular parameters with that substitution property. The proof uses one such
parameter as reference whenever it exists. This germ assertion leaves the
value at a singular parameter unspecified.
