# Fourier transform on rational Lie algebra tests

`FourierStatement` groups a change of measure on finite-dimensional spaces with its application and the Fourier identities for the [kernel data](Comparison.md). Throughout, $F$ is a characteristic-zero nonarchimedean local field, $|\cdot|_F$ is its residue-normalized absolute value, and the additive characters are nontrivial, continuous and unitary.

## Change of pairing

On an $F$-space $V$ with its module topology and Borel sets, take symmetric nondegenerate forms $B,B'$ and a linear automorphism $\tau$ satisfying

$$
\psi'(B'(x,y))=\psi(B(x,\tau y)).
$$

`SelfDualChangeStatement` asks for $d'X=|\det\tau|_F^{1/2}dX$ for the two self-dual additive measures. This version covers a change of character as well as a change of form, since the hypothesis is an identity of bicharacters. The square root is the positive one. Applying Fourier inversion twice introduces the inverse modulus of $\tau$ once, hence the square root in each measure. The statement uses a common universe for $F$ and $V$.

## Test identities

For an affine group scheme locally of finite type and arbitrary `Kernel` data, `TestFourierStatement` asks that `P.dx` be additive Haar and that `P.hat` satisfy

$$
\widehat f(X)=\int\psi(B(Y,X))f(Y)\,dY,\qquad
\widehat{\widehat f}(X)=f(-X).
$$

For $s\in F^\times$ and $n=\dim_F\mathfrak g$, the pullback $h(X)=f(s^{-1}X)$ must be a test with $\widehat h(X)=|s|_F^n\widehat f(sX)$. For a rational point $g$ the adjoint action must preserve `P.dx` and the pullback $h(X)=f(\operatorname{Ad}(g^{-1})X)$ must be a test with $\widehat h(X)=\widehat f(\operatorname{Ad}(g^{-1})X)$. Finally the change of pairing above must give $\widehat f\,'(X)=|\det\tau|_F^{1/2}\widehat f(\tau X)$. None of these identities involves orbital coefficients or requires `Kernel.IsKernel`.

The positive sign and inversion are from J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), I.7, p. 46, with the self-dual measure convention of *Le lemme fondamental implique le transfert* (1997), §1.1, p. 154. The change of form for tests is the calculation in the proof of Lemma 3.2, p. 163 of the latter article. The dilation and conjugation formulas are changes of variables, using the scalar determinant and the invariance of the form, respectively. The general pairing Fourier transform and dilation are described in [PairingFourier](../../HarmonicAnalysis/UnitConjugation/PairingFourier.md) and [FourierDilationDensity](../../HarmonicAnalysis/UnitConjugation/FourierDilationDensity.md).
