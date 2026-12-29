# Computing a modification class by a tame column norm

`tameNormLoop` proves [`TameNormLoopStatement`](TameNormLoop.md). Fix a
modification $P$ with loop $x$ in $G$ and any cocharacter $n$ lifting the
local class of $i_*(x)$. The proof compares two loops in the common group
$H$. One is $j_*(x)$. The other, $z$, is the image under $q$ of the
column for $n$ evaluated at the given point parameter $u$.

For each sheet $g$ take the linear form $B_g(t)=e(\alpha(g)n)(t)$.
The pairing identity and the representation law give
$B_{hg}(s t)=B_g(t)$. The product hypothesis for $z$ allows
[`tameRepresents_deckNorm`](../Local/TameOrbitProduct.md) to be applied
with these forms. It uses all right cosets of $\langle h\rangle$.
Only the identity coset contributes to the order and to the leading
coefficient on the kernel of the character sum, since all other sheets
have order zero and the sum of their exponents in each coset vanishes
on this kernel. Thus the evaluation of $z$ represents $B_1=e(n)$.
By the lift hypothesis, so does the evaluation of $j_*(x)$.

In `quotient_neutral`, subtracting the orders and dividing the leading
coefficients on the kernel gives `tameRepresents` for the zero form.
The period of $s$ and [`tameRepresents_zero_iff`](../Local/TameTorusQuotientProof.md)
then give `tameNeutral`. The assumed extension test applied to the actual
quotient loop yields a section $a$ of the model of $H$ over the disc with

$$
  j_*(x)=z\,a|_{\mathrm{punctured\ disc}}.
$$

This integral correction is precisely the factor allowed in the second
conclusion of [`discParameter`](DiscParameterProof.md). It computes the
image of the component of $P$ under $j$ as the image under $q$ of the
component of lattice degree $n$. The given degree identity for $f(n)$
has the same right hand side. Injectivity of the component map for $j$
proves $f(n)=[P]$ for every lift, as required by `ComputesLoopClasses`.
