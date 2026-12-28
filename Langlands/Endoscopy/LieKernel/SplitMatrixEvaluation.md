# Evaluation of the normalized Fourier kernel on split regular pairs

`SplitMatrixEvaluationStatement` isolates the second conjunct of
[`SplitMatrixTestStatement`](SplitMatrixTest.md) for each field and character.
This separates a pointwise calculation for **every** [normalized kernel](Analysis.md)
with the trace pairing from the construction of one for each ambient Haar measure.
The statement makes no existence assertion.

Let $F$ be a characteristic-zero nonarchimedean local field and $\psi$ a continuous
nontrivial unitary additive character of $F$. Identify $M_2(F)$ with the rational
Lie algebra of $G=\mathrm{GL}_2$ by `GeneralLinear.DualNumber.pointKernelLinearEquiv`.
For $a\ne b$, the point $X=\operatorname{diag}(a,b)$ is regular semisimple,
its rational Weyl group has order two, and its half-discriminant is $|a-b|_F$
for the residue-normalized absolute value.

If $P$ satisfies `Kernel.IsKernel` and its form is $B(U,V)=\operatorname{tr}(UV)$,
then for every $Z=\operatorname{diag}(c,d)$ with $c\ne d$ the value is

$$
 P.\mathrm{iHat}(X,Z)=\psi(ac+bd)+\psi(ad+bc).
$$

Both summands use the positive sign of the Fourier transform in `Kernel.hat`.
The coefficients use the self-dual Cartan measures in `Kernel.Expansion`.
