# The critical integral

`Stationary.critical` evaluates the integral near a rational conjugate $z$ of $x$ in the Cartan of $y$. The open set can be chosen inside any prescribed neighborhood of the corresponding quotient point. The integral is restricted further by $\|[y,j(p)]\|\le r$, where $j$ is the orbit map. For each sufficiently large fixed $C$ the conclusion holds for all sufficiently small positive $r$ and all $a$ with $|a|r^2=C$. It applies to any integrable function agreeing there with $\psi(aB(j(p),y))$.

In the transported chart on $Q=\operatorname{im}(\operatorname{ad}y)$ the gradient map has derivative $\operatorname{ad}y\circ\operatorname{ad}z$ restricted to $Q$. Each factor acts injectively on $Q$ by equality of the two Cartans and `WeylConcrete.lieDiscriminant_eq_det_adRange`. The linear term of the phase vanishes by Cartan orthogonality. Invariance of $B$ gives
$$
B([[z,w],w],y)=B([w,z],[y,w])=q(\pi w,\pi w).
$$
The operator norm of $B(-,y)$ transfers the third-order error estimate from the orbit chart to this scalar expansion. Thus `one_patch` applies with the half-quadratic term, using local triviality of the character and the integral over compact open subgroups from `StationaryGauss.integral_of_contains_ball`.

The result is the product of the chart density $N.a/N.b(y)$, the reciprocal of the two discriminant factors at $z$ and $ay$, the Weil index of $v\mapsto\psi(aq(v,v)/2)$, and $\psi(aB(z,y))$.
