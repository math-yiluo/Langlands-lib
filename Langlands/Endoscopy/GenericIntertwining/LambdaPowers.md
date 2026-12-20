# The square of the extension constant at a finite place

`LambdaPowersStatement` uses the common-closure model over a p-adic field.
Take intermediate fields $E\subseteq L$, a reciprocity family, a system of
local constants `IsSystem`, an additive character $\psi$ of $E$, and
self-dual Haar measures for $\psi$ and $\psi\circ\operatorname{Tr}_{L/E}$.
The extension constant `extensionLambda` is the quotient of the Langlands
constants at the center for $\operatorname{Ind}_{W_L}^{W_E}1_L$ downstairs
and $1_L$ upstairs. For every $w\in W_E$ with reciprocity image $-1$,
the statement is
\[
 \lambda(L/E,\psi)^2 = \det(\operatorname{Ind}_{W_L}^{W_E}1_L)(w),
 \qquad \lambda(L/E,\psi)^4=1.
\]
The determinant is the character of the actual induced exact virtual class.
No assumption that $w$ itself has order two is needed. The system, reciprocity
family and measures are supplied. The assertion does not construct these data
or treat archimedean fields.

The two powers occur in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Appendix A.6, proof of Lemma A.6.1, pp. 155–156. The square evaluates the
permutation determinant for a reduced root of type $\operatorname{Res}\mathrm{SL}_2$.
The fourth power also enters the calculation for $\operatorname{Res}\mathrm{SU}(2,1)$.
Here $E$ plays the role of their base field, and $L$ that of either of the
extensions $F_a$ or $E_a$.
