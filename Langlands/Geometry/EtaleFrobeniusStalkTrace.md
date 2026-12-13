# Evaluating the trace along a lift

Let $f:Y\to X$ be a finite étale surjection with a finite Galois action
$\rho_a$ as in `EtaleFrobeniusBoundedTrace`. Let $x:W\to X$ admit a lift
$y:W\to Y$. All three schemes are separated of finite type over the field
$\Omega$ of prime characteristic different from $\ell$. Choose expressions
$v_a=\rho_a\circ y$ for the translates, and write
$D_a:x^*\simeq v_a^* f^*$ for the comparison given by $f\circ v_a=x$.
Taking $W=\mathrm{Spec}(\Omega)$ gives the formula at a rational point.

For a bounded constructible complex $M$ in `LambdaAdicRealization.Realized`,
put $N=Rf_*f^*M$. The theorem `galoisLowerShriekTrace_at_lift` proves
`GaloisTraceAtLiftStatement`. The pullback along $x$ of the Galois trace on
$Rf_! f^* M$ is the sum over $a$ of the composites

$$
x^*Rf_! f^*M \longrightarrow x^*N \xrightarrow{D_a(N)} v_a^*f^*N
 \xrightarrow{v_a^*\epsilon_f} v_a^* f^*M \xrightarrow{D_a(M)^{-1}} x^*M.
$$

The first map is proper comparison. Removing it gives the analogous formula for
ordinary direct image proved by `galoisTrace_at_lift`.

The proof pulls `boundedGaloisTrace_pullback` back along $y$ and transports the
sum by the comparison for $f\circ y=x$. For each term, `translate_paste`
identifies the comparison through $y$ and $\rho_a$ with the one through $v_a$
by associativity of pullbacks. Naturality moves the counit through that
comparison. This gives the direct image formula, and precomposition with the
proper comparison distributes over the sum.
