# The Lie action on fractions

For a complex Lie representation $\pi$ and $Y$ with nilpotent adjoint
operator, `VectorLocalization.lieAction` extends the action to the localization
at $T=\pi(Y)$. The denominator acts by the invertible operator `op`, and the
canonical map with denominator exponent zero intertwines the actions.

Write $F_n(a,x)$ for the desired action of $a$ on $T^{-n}x$. The defining
commutator forces the recurrence

$$T F_{n+1}(a,x)=F_n(a,x)+F_{n+1}([Y,a],x).$$

After shifting by the inverse of $T$, the correction operator on bilinear maps
is nilpotent because it precomposes the first argument by $\operatorname{ad} Y$.
The proof iterates a finite geometric sum to solve the recurrence. Induction
on the denominator and the nilpotence of the adjoint show that the solutions
respect the direct limit relation. The same inductions in both Lie arguments,
using the Jacobi identity, prove the bracket law. This construction uses only
linear localization and the commutator identity, including for modules on
which $T$ has a kernel.
