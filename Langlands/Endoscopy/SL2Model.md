# Normalized induction and the open cell of SL₂

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.6, pp. 48–51 and §2.7, pp. 58–59, Proposition 2.7.3 and its proof. Registered PDF `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Coordinates

In `Langlands.Endoscopy.SL2`, `G F` is the matrix special linear group of degree two and `B F` is `GroupScheme.SpecialLinear.BinaryUpper.subgroup F`, the subgroup cut out by the vanishing lower left entry. Write

$$
 m(a)=\begin{pmatrix}a&0\\0&a^{-1}\end{pmatrix},\quad
 n(b)=\begin{pmatrix}1&b\\0&1\end{pmatrix},\quad
 w=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$

These are `sl2Diag`, `sl2Upper` and `sl2Weyl` in `GroupScheme.SplitExistence`. The lift is the Langlands–Shelstad representative for the standard splitting. `first` inverts the last diagonal character. It takes `upper a b`, the element $m(a)n(b)$, to $a$. The matrix identities `root_action` and `weyl_action` give $m(a)n(b)=n(a^2 b)m(a)$ and $wm(a)=m(a^{-1})w$. Thus the positive root is twice the weight $a\mapsto a$, the latter pairing to one with the coroot $m$. The parameter of §2.6 gives $|a|^s$. Conjugation scales additive Haar measure by $|a|^2$, giving the additional positive half modulus $|a|$.

`chart b` is $u(b)=w^{-1}n(b)$, with bottom row $(1,b)$. For $x\ne0$, `chart_mul_chart` proves

$$
u(x)u(b)=m(x^{-1})n(-x)u(-x^{-1}+b).
$$

The upper right entry of the triangular factor is $-1$. The proofs evaluate the two-by-two products entrywise, using the explicit inverse formula for `chart_matrix` and the unit inverse laws.

## Induction and tests

Let $F$ be a nonarchimedean local field. `principalSeries χ s` is `Induction.normalizedSmoothInduced` for `halfModulus` and the inflated scalar representation `inducing χ s`. The power character uses `Shahidi.complexPower` applied to the residue-normalized `Plancherel.fieldNormUnits`. The half modulus has open kernel by continuity of `first` and local constancy of that norm. `Sections` uses [InductionTransport](InductionTransport.md), with right translation and one open right stabilizer per function. `IsSection` means membership in the image of evaluation on this module.

`TestModelStatement` asks for equivalence with the open stabilizer condition together with

$$
f(m(a)n(b)g)=\chi(a)|a|^{s+1} f(g).
$$

It also asks that the unique section restricting to a given Schwartz–Bruhat function $\varphi$ on $u(b)$ be `test χ s φ`. For bottom row $(c,d)$ it is zero when $c=0$ and $\chi(c^{-1})|c^{-1}|^{s+1}\varphi(c^{-1}d)$ otherwise. This formula follows by factoring $g$ as an upper triangular element times $u(c^{-1}d)$. The model statement extends the construction on p. 58 to all continuous quasicharacters and all Schwartz–Bruhat tests. It does not require the Fourier support hypothesis used later for integration. The statement is given here without its proof.

`intertwine μ f g` and `omega ψ μ f` are the raw integrals $\int f(u(x)g)\,d\mu(x)$ and $\int f(u(b))\psi(-b)\,d\mu(b)$. Their use as analytic values requires convergence. The formulas on p. 58 take $\mu$ self-dual for $\psi$.

## Relation to other models

`Representation.Shahidi.LocalCoefficientPadic` uses two GL blocks, tensor factors and measures on rectangular matrices. `Shahidi.GeneralLocalCoefficientGammaStatement` compares GL coefficients and pair factors. Even for two blocks of size one the two determinant powers have parameters $s/2$ and $-s/2$, which combine to $s$ on $m(a)$. This observation alone gives no identification of the lifts, measures or integrals. `Endoscopy.WhittakerTwist` specifies preservation of a given functional by a twisting equivalence. Here the Jacquet integral itself and its change under an integral operator between different principal series are the objects to compare.
