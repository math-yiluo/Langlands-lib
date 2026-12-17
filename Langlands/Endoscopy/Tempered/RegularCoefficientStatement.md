# Comparing regular coefficients on matching tests

This is the comparison common to Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, Appendix D.3, pp. 183–185, and D.4, pp. 188–189. The statement
isolates the use of homogeneity and of the two transfer formulas. The local
expansion, transfer, separation and Whittaker inputs are hypotheses here.

## Characters and expansions

Let \(G,H\) be locally profinite groups with Haar measures \(\mu,\nu\).
`CharacterFamily` is a family of irreducible admissible representations on
complex vector spaces. Two indices may give equivalent representations.
For finite index sets \(I,J\), let \(\pi,\sigma\) be such families on \(G,H\).
The distribution `π.weighted μ c` evaluates on a Schwartz–Bruhat test \(f\)
as \(\sum_{a\in I}c_a\operatorname{tr}(\pi_a(f))\), using the integrated
action with \(\mu\). The other side has weights \(t_b\) and measure \(\nu\).

`Expansion` records test maps \(C_n\) from a space \(Y\) to the group,
a linear transform \(\mathcal F\) of tests on \(Y\), distributions \(m_r\)
and \(m_b^-\) on \(Y\) indexed by finite sets \(O,K\), and coefficients.
`Expands μ π A` requires, for each \(a\) and each test \(x\) on \(Y\),
that eventually in \(n\)
\[
 \Theta_{\pi_a}(C_n x)
 =\sum_{r\in O} A_{ar}m_r(\mathcal F x)
  +\sum_{b\in K} \rho_n^{d_b} A^-_{ab}m_b^-(\mathcal F x),
 \qquad \rho_n\to 0,\quad d_b>0.
\]
The eventual equality allows the support threshold to vary with the test
and representation. There is a second expansion \(B\) on \(Z\) with
regular index set \(P\), test maps \(C'_n\), transform \(\mathcal F'\)
and regular distributions \(m'_s\).

In the intended local application, \(Y,Z\) are the two Lie algebras,
the transforms use the chosen additive character and corresponding forms,
and the distributions are nilpotent orbital integrals. The chart tests
incorporate the exponential chart, contraction by a square and division
by the common regular homogeneity. With contraction by \(\lambda_n^2\)
one expects \(\rho_n=|\lambda_n|\) and \(d_b\) the difference between
the regular orbit dimension and the dimension of the smaller orbit.
The formulation only uses the resulting expansion on tests. It requires
no particular construction of the charts or transforms.

## Transfer and comparison

Write \(M,L\) for matching of group tests and of tests on \(Y,Z\),
respectively. `Transfers A B M L γ Δ` requires that every \(x\) have a
match \(y\) for \(L\). For every such pair, \(C_n x,C'_n y\) must match
for \(M\) eventually, and
\[
 L(\gamma\,\mathcal F x,\mathcal F' y), \qquad
 \sum_{s\in P}m'_s(y)=\sum_{r\in O}\Delta(r)m_r(x).
\]
Thus the Fourier scalar is on the \(G\) side of the matching relation.
The second formula is the regular orbital transfer used in D.3, p. 184.
In D.4 the scalar is the quotient of the two Weil indices in the order
\(G,H\), with the same nontrivial additive character.

Fix \(r_0\in O\) and a subgroup character \((U,\chi)\) of \(G\).
For every \(s\in P\) fix a subgroup character \((U'_s,\chi'_s)\) of \(H\).
Genericity means that the corresponding space of Whittaker functionals
is nontrivial. Assume the following conditions.

* The distributions \(m_r\circ\mathcal F\) are linearly independent.
* \(A_{ar_0}\) and \(B_{bs}\) are the genericity indicators for \(\pi_a\)
  and \(\sigma_b\) at the indicated data. These are the regular coefficient
  identities used in D.3, p. 184, including the dyadic case.
* For every \(s\), precisely one \(\sigma_b\) is generic for its datum and
  that index satisfies \(t_b=1\). This is the part of strong genericity
  needed after taking the value of the packet pairing at the identity.
* For every \(M(f,f')\), the weighted character of \(\sigma\) on \(f'\)
  equals that of \(\pi\) on \(f\).

`RegularCoefficientStatement` concludes
\[
 \sum_{a\in I,\ \pi_a\ \mathrm{generic}} c_a=\gamma\,\Delta(r_0).
\]
In D.3 the weights on \(G\) come from the packet pairing. In D.4 they
include the scalar of proportionality and the diagonal entries of the
intertwining operators. Evaluation of the product of transfer factors
and the calculation of the operator on the generic constituent are
separate steps.
