# Pullback of the bounded constructible Galois trace

Let $f:Y\to X$ be a finite étale surjection of separated finite type schemes over
$\Omega$, with a finite group of deck transformations $\rho_a$ satisfying the
Galois action hypothesis on the underlying schemes. The convention for the action
is $\rho_b\circ\rho_a=\rho_{ab}$. Write $D_a:f^*\simeq\rho_a^* f^*$ for the
pullback comparison induced by $f\circ\rho_a=f$.

`boundedGaloisTrace_pullback` proves `BoundedGaloisTracePullbackStatement` for
a bounded constructible complex $M$ with the algebraically closed $\ell$-adic
coefficients of `LambdaAdicRealization.Realized`, where $\ell$ differs from the
prime characteristic of $\Omega$. Set $N=Rf_*f^*M$. The morphism
$f^*N\to f^*M$ obtained by pulling back the Galois trace is the sum over $a$ of

$$
f^*N \xrightarrow{D_a(N)} \rho_a^*f^*N
 \xrightarrow{\rho_a^*(\epsilon_f(f^*M))} \rho_a^*f^*M
 \xrightarrow{D_a(M)^{-1}} f^*M.
$$

This is the restriction of `derivedGaloisTrace_pullback`. The proof applies the
faithful additive inclusion into the derived category. Under this inclusion the
trace is the derived trace by its definition in `ProEtaleGaloisTrace`. Each
summand agrees with the derived summand by compatibility of pullback on
morphisms and the counit comparison in `TraceFormula.OrdinaryKunnethGlobal`.
For the two comparison maps the proof eliminates the equality defining the
factorization, reducing to the underlying maps of the usual composition isomorphism.
