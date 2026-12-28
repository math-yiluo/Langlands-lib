# Recovering the two Weyl phases

Let $X=D(a,b)$, $X'=D(b,a)$ and $Z=D(c,d)$ be regular diagonal matrices.
For the [localized test](SplitMatrixLocalTest.md) set

$$
 M=\int_{F^2}J(D(p,s),f)\,d\lambda(p)\,d\lambda(s).
$$

This number is [nonzero](SplitMatrixMass.md). Include $Z$ among the Cartan
representatives and apply `Kernel.Expansion`. By [the single summand formula](SplitMatrixCartan.md)
and constancy of the kernel wherever $J$ is nonzero, `J_hat_local` gives

$$
 J(X,\widehat f)=\tfrac12 P.\mathrm{iHat}(X,Z) M.
$$

The permutation matrix takes $X$ to $X'$. Invariance in the first argument of
the kernel gives the same right hand side for $X'$. On the other hand,
`J_hat_sum` adds the two [split Fourier formulas](SplitMatrixFormula.md).
Absolute integrability permits adding the two integrands. Their phase sum is
constant wherever the orbital integral is nonzero, giving

$$
 J(X,\widehat f)+J(X',\widehat f)=(\psi(ac+bd)+\psi(bc+ad))M.
$$

Comparing the two expressions and cancelling $M$ gives `iHat_diag`, with
$bc+ad$ written as $ad+bc$.
