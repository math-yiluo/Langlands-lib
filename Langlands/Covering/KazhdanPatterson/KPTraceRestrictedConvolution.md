# Convolution on a quotient of a restricted product

`kpTraceRestrictedFactors` relates a continuous compactly supported function
on a group $H$ to local continuous compactly supported factors. Its pullback
by $q$ is their restricted product and almost all factors are one on the
specified levels. The homomorphism $q$ can have a kernel, as for an adelic
cover obtained from local covers.

Suppose $q$ is continuous and onto. Use a two-sided Haar measure on $H$ and
inversion-invariant local Haar measures with the indicated topological and
measure hypotheses. For three such products $F,B,U$, suppose each local
convolution is $f_i*b_i=c_i u_i$ with $c_i\ne 0$. `SquareTail` requires
that outside a finite set, for every level element $k$,
$f_i(y)b_i(y^{-1}k)=|f_i(y)|^2$. Then `convolution` gives $U=a(F*B)$ for
some scalar $a$.

The proof derives `integral` from `kpTraceTwoSidedFactors.integral_finprod`
by inserting a finite tuple of local elements into the restricted product
and applying $q$. For nonzero $U$ every $f_i$ is nonzero somewhere, and one
can use the identity as a witness almost everywhere. Thus $F$ is nonzero
at a point and $D=\int |F|^2$ is positive. Write $d_i=\int |f_i|^2$.
Evaluation at the identity shows that $d_i=c_i$ off a finite set. For any
argument of the global convolution, lift it to the restricted product and
enlarge that set to include all components outside the levels. The global
convolution integrand and $|F|^2$ then agree in their local factors away
from the enlarged set. Comparing their integrals gives the scalar
$D^{-1}\prod_i(d_i/c_i)$ independently of the argument. If $U=0$, the
scalar zero suffices.
