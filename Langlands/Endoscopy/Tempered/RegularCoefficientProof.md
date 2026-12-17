# The regular part of a weighted character identity

`regularCoefficient` proves `RegularCoefficientStatement`. Given the two
local expansions, matching and transfer laws, genericity hypotheses and
linear independence in the statement, it shows that
\[
  \sum_{a\in I,\ \pi_a\ \mathrm{generic}} c_a = \gamma\,\Delta(r_0).
\]
Genericity here refers to the chosen subgroup character \((U,\chi)\) of
\(G\). The argument counts occurrences, so distinct indices may represent
equivalent irreducibles.

## Taking the regular limits

Fix a test \(x\) on \(Y\). The normalized charts \(C_n\) in `Expands`
already account for the homogeneity of the regular terms. The lemma
`regularLimit` gives
\[
  \sum_a c_a\Theta_{\pi_a}(C_n x)
  \longrightarrow
  \sum_{r\in O}\left(\sum_a c_a A_{ar}\right)m_r(\mathcal F x).
\]
The proof interchanges the finite sums on the right and treats each
representation separately. For a lower orbit \(q\), the factor
\(\rho_n^{d_q}\) tends to zero because \(\rho_n\to0\) and \(d_q>0\).
Its coefficient and its distribution evaluated at \(\mathcal F x\) are
constant in \(n\). The finite sum of lower terms therefore tends to zero.
The eventual expansion for this representation and test gives the desired
limit for its trace. Multiplication by the fixed weight and finite summation
preserve these limits.

Choose \(y\) on \(Z\) with \(L(x,y)\). Apply `regularLimit` again, now
with the charts \(C'_n\) and the factors \((\rho'_n)^{d'_{q'}}\) of the
second expansion. Its own convergence and positive gaps suffice. For each
\(s\in P\), the indicator formula for \(B_{bs}\) leaves only the unique
index generic for the datum at \(s\), whose weight is one. Thus
\(\sum_b t_b B_{bs}=1\). The two chart tests eventually match, so their
weighted traces are eventually equal. Uniqueness of limits identifies the
first regular limit with \(\sum_{s\in P}m'_s(\mathcal F' y)\).

## Transferring and separating coefficients

Fourier compatibility gives \(L(\gamma\,\mathcal F x,\mathcal F' y)\).
Applying regular orbital transfer to this pair and using linearity gives
\[
 \sum_{s\in P}m'_s(\mathcal F' y)
 = \sum_{r\in O}\Delta(r)m_r(\gamma\,\mathcal F x)
 = \sum_{r\in O}\gamma\,\Delta(r)m_r(\mathcal F x).
\]
Since this comparison holds for every \(x\), extensionality gives an
equality of linear combinations of the maps \(m_r\circ\mathcal F\).
Their linear independence gives \(\sum_a c_a A_{ar_0}=\gamma\Delta(r_0)\).
Substitution of the genericity indicator for \(A_{ar_0}\) proves the claim.

This is the comparison in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
Appendix D.3, pp. 182–185, and D.4, pp. 188–189. There \(\gamma\) is the
Weil index for \(G\) divided by that for the endoscopic group, with
synchronized forms, and \(\Delta\) is the Whittaker-normalized regular
orbital factor. The evaluation of their product at the chosen orbit uses
Lemmas D.3.1–2 on pp. 186–188 and is separate from this comparison.
The source is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
