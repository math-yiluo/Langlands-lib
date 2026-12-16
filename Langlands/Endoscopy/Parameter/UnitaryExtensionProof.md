# The image of ordinary unitary restriction

`Langlands.Endoscopy.Parameter.UnitaryExtension.extension` proves
[`ExtensionStatement`](UnitaryExtension.md). Let $H$ have index two in $W$
and choose $c\in W\setminus H$. Write $\gamma(h)=c^{-1}hc$, $d=c^2$,
$G=\mathrm{GL}_N(\mathbb C)$ for $N>0$, and $\varepsilon=(-1)^{N-1}$.
For a homomorphism $\rho:H\to G$, the theorem identifies two equivalent
criteria for $\rho$ to be the restriction of a section of the unitary
L-group over $W$.

## From a section to a matrix and back

Suppose $s$ restricts to $\rho$ and write $s(c)=(C,c)$. By
[`reconstruction`](UnitaryExtensionReconstruction.md), the pair $\rho,C$
satisfies the lift relations
$$
\rho(h)C=C\theta(\rho(\gamma(h))),\qquad C\theta(C)=\rho(d).
$$
Here $\theta(X)=\Phi(X^{-1})^t\Phi^{-1}$ for the signed antidiagonal
matrix $\Phi$. By [`gram`](UnitaryExtensionGram.md), these relations
are equivalent to the following identities for $A=\Phi C^{-1}$.
$$
\rho(\gamma(h))^t A\rho(h)=A\quad(h\in H),\qquad
A^t=\varepsilon A\rho(d).
$$
The matrix $A$ is invertible, and `neg_one_pow_eq_or` gives
$\varepsilon\in\{1,-1\}$. Thus $A$ witnesses `HasMatrixParity`.

Conversely, given an invertible witness $A$, take $C=A^{-1}\Phi$.
Then $\Phi C^{-1}=\Phi\Phi^{-1}A=A$. Applying `gram` backwards gives the
lift relations for this $C$, so `reconstruction` supplies a section with
restriction exactly $\rho$ and value $(C,c)$ at $c$. Forgetting the value
at $c$ gives `Extendible`.

## Bilinear criterion

The proof composes the matrix criterion with the reverse of
[`parityMatrix`](ParityMatrix.md) at the same sign. Under
$B(x,y)=x^tAy$, invertibility becomes nondegeneracy and the two equations
become
$$
B(\rho(\gamma(h))x,\rho(h)y)=B(x,y),\qquad
B(x,y)=\varepsilon B(y,\rho(d)x).
$$
Existence of such a complex bilinear form is precisely `ForUnitary`.

This is the algebraic image calculation for standard base change
($\chi_+=1$) in C. P. Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, §2.2, pp. 11–13, (2.2.3)–(2.2.8) and
Lemma 2.2.1, `mok-1206-0882-v5`, PDF SHA-256
`48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
The argument works with actual homomorphisms of abstract groups. It leaves
admissibility and injectivity on conjugacy classes outside its scope.
