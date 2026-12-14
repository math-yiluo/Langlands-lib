# The regular cone on a theta-stable Cartan

On any theta-stable Cartan algebra $\mathfrak h$, use the form $B$ defined by `compactCartanPhase`, the restriction of the negative regular trace pairing. The definition of this form makes sense for the entire Cartan algebra even when there are split directions. Define `cartanPhaseInvolution` by $JX=-X^\dagger$. It is a linear involution by theta stability and involutivity of the positive algebra involution. Invariance of regular trace under the latter and cyclicity of trace give $B(JX,Y)=B(X,JY)$. Positivity of the algebra involution gives $B(JX,X)>0$ for $X\ne 0$.

## Regular directions

The regular elements form the complement of the finitely many root kernels, hence an open conull set for every additive Haar measure. Since $\alpha(JX)=-\overline{\alpha(X)}$, replacing $X$ by $b(X+JX)+c(X-JX)$ multiplies the real and imaginary parts of $\alpha(X)$ by $2c$ and $2b$ respectively. Both factors are positive when $b,c>0$, so this operation preserves regularity.

## Quadratic errors

These properties give the geometric hypotheses of `IsQuadraticError` from `Langlands.Analysis.QuadraticComparison`. The theorem `isQuadraticError_cartan` uses them to package a sequence of quadratic integrals as such an error, assuming amplitudes supported in a common ball, smooth on the regular cone and tending uniformly to zero there with all derivatives. The dimension in the error is the Lie rank by `finrank_cartan_eq_rank`.
