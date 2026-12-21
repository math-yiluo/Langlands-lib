# Standard base change from the unitary torus

Let $E/F$ be a quadratic extension of number fields in a fixed algebraic
closure of $F$. Use $W=\Gamma_F$ and $W_E=\operatorname{Gal}(\bar F/E)$.
Mok, *Endoscopic classification of representations of quasi-split unitary
groups*, arXiv v5, §2.1 pp. 7–8, gives the dual of
$\operatorname{Res}_{E/F}GL_N$ with Galois action through the exchange of
the two factors. For $N=1$, put $P=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$
and $p(\sigma)=1$ on $W_E$, $P$ elsewhere. In the two-dimensional matrix
model the ambient extension and (2.1.2) are
\[
 B=\{(\operatorname{diag}(x,y)p(\sigma),\sigma):
 x,y\in\mathbb C^\times,\ \sigma\in W\},\qquad
 \theta(g)=P\,{}^tg^{-1}P.
\]
All lifts here depend on the Galois element only through its restriction
to $E$. Thus the permutation and twist formulas on the Weil group use the
same finite quotient. The coefficient uses absolute Galois cohomology.

`IsUnitaryOne` imposes these two equations on a [SimpleTwist](SimpleTwist.md).
`UnitaryOneDatumStatement` asserts existence and identifies the twist on
the factors as $(x,y)\mapsto(y^{-1},x^{-1})$, fixing the lifts $p(\sigma)$.
Writing $d(g)=\operatorname{diag}(g,\theta(g))$, the entire endoscopic
extension in the four-dimensional realization must be
\[
 \{(d(\operatorname{diag}(x,x^{-1})p(\sigma)),\sigma):
 x\in\mathbb C^\times,\ \sigma\in W\}.
\]
This is (2.1.9) p. 9 with $\kappa=+1$, $\chi_+=1$, and $\Phi_1=1$.
The twist element is the interchange of the two two-dimensional summands.
The relevant simple coefficient in (4.2.7) p. 90 is
$\widetilde\iota(1,U_1)=\tfrac12|\overline{Z(\widehat U_1)^{\Gamma_F}}|^{-1}
|\widetilde{\operatorname{Out}}_1(U_1)|^{-1}$.
The statement concerns the matrix datum only.

## Source

- `mok-1206-0882-v5`, arXiv v5, §2.1 pp. 7–9, (2.1.2), (2.1.9), and §4.2 pp. 89–90, (4.2.4)–(4.2.7), SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
