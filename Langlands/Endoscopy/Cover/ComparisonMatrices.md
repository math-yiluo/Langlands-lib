# Comparing the two Weil matrices

`ComparisonMatricesStatement` gives the matrix calculation in the proof of
Proposition 4.5.1 of Kaletha, *Covers of reductive groups and functoriality*,
pp. 66–68, especially (4.5.1) (`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
It applies to the two witnesses in `TransferFactor.IsDeltaIIITwoCocycle`
with common dual torus inclusion $j$ and common map $q$ from the Weil
group. It does not require surjectivity of $q$.

`ChiCoordinates` records the LS §2.6 cochain $r$ for one fixed system of
representatives, and a Tits representative $m(w)$ for each relative Weyl
element. Every `IsChiEmbedding` admits these coordinates. Given any such
coordinates for the two embeddings, write their matrices as
$$
c_G=j(r_G)m_G s_0,\qquad c_H=j(r_H)m_H s_H,\qquad c_H=j(c)c_G.
$$
Set $g=m_Gs_0$ and $h=j(r_1)m_Hs_H$. The ratio $hg^{-1}$ lies in the
image of $j$. Its preimage `sectionParameter j h g` is
$$
 (r_G/r_H)c\,r_1.
$$
This holds for every correcting cochain $r_1$ in the common dual torus.
If its image commutes with $m_H$, the matrix of this parameter is
$m_H(j(r_1)s_H)g^{-1}$. With $j(r_1)s_H=x^{-1}n_G(\sigma_{H,G})s_0$,
this is exactly (4.5.1). The convention is that $r_1^{-1}$ parametrizes
$\mu_1$, so dividing by $\mu_1$ contributes $r_1$.

The common torus here is that of the matrix realization of the two
embeddings. A central correction living only in a larger auxiliary dual
torus requires transport to that torus before evaluating parameters.
The matrix comparison by itself makes no assertion of such transport,
existence of an L-embedding, or independence of the choice of $c$.
