# Interpolating a stabilizer endomorphism

Let a finite group $W$ act on a set $X$, and let $R$ be a $W$-stable subalgebra of functions on $X$ over a field of characteristic zero. Assume that $R$ separates points. On a fixed finite dimensional vector space $V$, let $A(w,x)$ be a linear cocycle with identity at the unit. For each $w$, a single nowhere vanishing function in $R$ must clear the denominators of all matrix entries of $A(w,-)$.

`EquivariantInterpolation` says that an endomorphism $L$ commuting with the action of the stabilizer at $x_0$ extends to a family $E$ with entries in $R$ satisfying

$$E(wx) A(w,x) = A(w,x) E(x).$$

The statement is an algebraic consequence of interpolation on the finite orbit and averaging over $W$. It abstracts the step of extending an operator on a fixed space of principal series to a family in the character parameter. In that application, $R$ consists of restrictions of Laurent polynomials and the normalized operators have denominators from the spherical factors. The Fourier image problem motivating the construction is discussed in Silberger, *Introduction to Harmonic Analysis on Reductive p-adic Groups* (1979), §5.5.3, pp. 348–349.
