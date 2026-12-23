# The Pfaffian adjugate identity

`Langlands.Endoscopy.Tempered.PfaffianAdjugateStatement` gives a matrix
identity used to build a centralizer basis for the even orthogonal case
of the regular orbit comparison in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It is derived from the determinant transformation
law of the alternating sum.

Let $F$ be a nontrivially normed field of characteristic zero. For a finite
set $J$ and a bijection $e$ from $J\times\{0,1\}$ to the matrix indices,
put $P=\operatorname{pfaffianSum}(e,-)$ with its full multiplicity. Give
matrices the entrywise supremum norm. Suppose $A,H$ are skew matrices and
$P$ has Fréchet derivative $l$ at $A$ with
$l(Y)=\operatorname{tr}(HY)$ for every skew matrix $Y$. Then
$$
HA=AH=\frac{P(A)}2 I.
$$
The formula includes singular $A$.
