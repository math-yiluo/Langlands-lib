# Closed fibre weights and the integrated diagonal

`WeightedKernelStatement` is an operator step in the interpretation of
Levi terms in the descent formula of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.2, p. 471.
In a compact picture one seeks to compute a trace by integrating the
diagonal of an operator kernel. For an unweighted model see
`ParabolicPair.exists_pos_map_and_inducedLeviKernelOperator_eq_extension`
in `InducedCompactPictureLeviZeroExtension`. The formulation here isolates
how a closed weight passes through the two integrals involved and how
trace class descends. It applies to a general compact probability space.

Let $X$ be compact and second countable with Borel probability $\mu$ and
let $E$ be a separable complex Hilbert space. Let $A,B$ be norm-continuous
operator kernels on $X\times X$ with $B(x,y)v=W(A(x,y)v)$ for a closed
linear operator $W:D\subset E\to E$. This includes the condition that each
$A(x,y)v$ belongs to $D$. Write $K_A$ and $K_B$ for the associated integral
operators on $L^2(X,E)$. Realize the compact model $H$ by bounded maps
$i:H\to L^2(X,E)$ and $p:L^2(X,E)\to H$ with $pi=1$. Suppose
$K_A=iUp$ for an operator $U$ on $H$. Assume a trace-class operator $T$
on $H$ acts by $i(Tv)(x)=W(i(Uv)(x))$ almost everywhere for every $v$,
again including membership in the domain.

Then $K_B=iTp$. Its integrated diagonal $V=\int_X B(x,x)\,d\mu(x)$
satisfies
$$ Vv=W\left(\int_X A(x,x)v\,d\mu(x)\right). $$
In particular the integral on the right lies in $D$. Moreover $V$ is
trace class and $\operatorname{tr}_H T=\operatorname{tr}_E V$. No trace
class assumption on individual $B(x,x)$ is needed. The route to this
conclusion uses `continuousOperatorKernel_trace` on finite-dimensional
projections of the output and strong continuity of trace pairings. The
closed graph permits integration of the weighted vectors.

The statement leaves identification of the kernels, compact model and
diagonal integral for a particular group and choice of measures separate.
