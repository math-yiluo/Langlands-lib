# The symmetric orbit product over the base field

`SymmetricRootProductStatement` derives the norm-plane part of the rescaling
calculation in the proof of AGIKMS, Appendix D, Lemma D.3.1, p. 187. The same
quadratic characters occur there in the change of splitting and in the change
of Weil index.

Let $K/F$ be Galois over a nonarchimedean local field of characteristic zero.
Take a Galois root set $R$, $a$-data $A$, and coefficients $b_\alpha$ fixed
by the stabilizer of $\{\alpha,-\alpha\}$. From the orbits meeting
$R\setminus R_H$ take the symmetric ones, with representative $\alpha_i$
chosen by `out`. This also allows $R_H=\varnothing$ and requires no stability
of the excluded finset. For each such orbit the statement supplies the finite
fixed field $E_i=F_{\pm\alpha_i}$ of this stabilizer with its spectral norm,
the nonsquare $d_i=A_{\alpha_i}^2$ and the unit $t_i=b_{\alpha_i}$ in that field.

On the product of the $E_i^2$, put $N_i(x,y)=x^2-d_i y^2$. The product has
a compact open exhaustion. For every nontrivial continuous unitary additive
character $\psi$ of $F$ and every choice of units $u_i$ of $E_i$, the two
characters obtained by applying $\psi$ to

$$
\sum_i \operatorname{Tr}_{E_i/F}(u_i N_i),\qquad
\sum_i \operatorname{Tr}_{E_i/F}(u_i t_i N_i)
$$

satisfy `RootRescaling` with sign $\prod_i\kappa_{\alpha_i}(b_{\alpha_i})$.
Each factor is $+1$ on root norms and $-1$ otherwise. The free coefficients
$u_i$ account for the initial value of the quadratic form in the chosen
coordinates. Identifying a given Lie algebra summand with these planes is
a separate geometric step.
