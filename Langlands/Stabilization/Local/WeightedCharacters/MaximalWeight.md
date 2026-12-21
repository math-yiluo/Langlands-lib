# Stabilization of one weight in relative rank one

`MaximalWeightStatement` is the single-weight lemma of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.1, bottom of
p. 1179 and p. 1180. The parameter comes from the endoscopic Levi datum
$E=M'$. Write $Z=Z(\widehat M)^{\Gamma_F,\widehat\theta}$ and
$T=Z^0$, placed in the ambient matrices by $\iota$. The character
$\alpha$ on $Z$ extends the weight on $T$ as on p. 1175. All arguments
of the partial L-functions are in the coordinate $z=d\alpha(\lambda)$.

## Contributions

For the partial L-function $F$, put $f(z)=F(z)/F(z+1)$. The real input
`vol` is the covolume of $\mathbb Z d\alpha$ in the measured line
$\mathcal A_{\widetilde M}^{\widetilde G}$. The same number is used on
the endoscopic side under the measure-preserving identification of the
lines carrying $d\alpha$ to $d\alpha'$. The functions in the module are

$$
 \texttt{maximalWeight}(v,F)(z)=\frac{v}{2}\frac{f'(z)}{f(z)},\qquad
 \texttt{stableMaximalWeight}(B,K,v,F)(z)
   =[K:B]^{-1}\texttt{maximalWeight}(v,F)(z).
$$

The first is the contribution to $r$ and the second is the contribution
to $s$ for the endoscopic group. These are single weights, before adding
the inverse weight. Meromorphic equality means agreement on punctured
neighborhoods, including around poles.

## The two index sets

Use the matrix realization of `SpectralShift` for the Levi $R$ and pull
back the ambient dual group along $\iota$ for the adjoint action. The
statement assumes the inclusions, normalizations, central cocycle action
and Frobenius compatibility of that calculation. The weight is surjective,
as for a character nontrivial on the connected complex torus. The inputs
include a continuation `HasPartialL` of the full weight factor.

In $T$ let $A=Z(\widehat G)\cap T$. The map
$p:T\to Q=Z/\ker\alpha$ is given with its defining compatibility with
$\iota$ and is assumed surjective. This is the projection used on p. 1180,
where $Z=Z(\widehat G)^{\Gamma_F,\widehat\theta} Z^0$ and $\alpha$ is
trivial on the first factor. Write $K=\ker p$ in $T$. The rank-one
hypotheses used are $A\subset K$ (allowing equality) and $[K:A]<\infty$.
`weightClass` is the induced map $T/A\to Q$. The quotient $T/A$ represents
the translates of the endoscopic element modulo the ambient fixed centre.

The statement gives a finite set $S\subset Q$ of exactly the nonzero
`adjointPiece` summands and a finite set $U\subset T/A$ of all classes
above $S$. It gives $|U|=|S|[K:A]$, identifies `weightClass` on
representatives and asserts meromorphy of the full contribution.

## Endoscopic comparison

Take continuations $M_q$ of the Euler products of the summands for $q\in S$.
For $t\in U$ give an elliptic datum $D_t$ with element $\iota(E.s)y$
for a representative $y$ of $t$. Impose the Levi inclusion on extensions,
the two `HasFixedCentreCoordinates` conditions of `LeviCoefficient`, and
$B_t=Z(\widehat{G'(t)})\cap T\subseteq K$. The last containment expresses
that a weight occurring in the endoscopic adjoint action is trivial on
the endoscopic centre. The construction of the data and verification of
these geometric hypotheses are external inputs. The partial L-function
on the endoscopic side is that of the translated centralizer weight
space, indexed by $q=\texttt{weightClass}(t)$.

The conclusions give $A\le B_t$, finiteness of $[K:B_t]$ and

$$
 i_{\widetilde M}(\widetilde G,G'(t)) [K:B_t]^{-1}=[K:A]^{-1}.
$$

Here `iLevi` is defined by the barred centre orders. The final equality
of germs is

$$
 r_{\widetilde M}^{\widetilde G}(\alpha,c^V_\lambda)
 =\sum_{t\in U} i_{\widetilde M}(\widetilde G,G'(t))
   s_{M'}^{G'(t)}(\alpha',c^V_\lambda).
$$

In this formula the summands outside $U$ are omitted because the
corresponding weight space is zero. The covolume is a common scalar,
so the equality holds for every real value of that input.
