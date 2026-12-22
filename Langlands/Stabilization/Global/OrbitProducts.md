# Leading orbits from products of local standard character expansions

`OrbitProductsStatement` states a finite part of the vanishing arguments of Arthur, *The endoscopic classification of representations*, §3.5, pp. 154–164, especially (3.5.6), (3.5.8), (3.5.10)–(3.5.12). The same argument applies to each of the unitary comparisons of Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 98–100, (4.3.26) and (4.3.31). This module isolates the order and sign calculation from the realization of orbit values by compatible tests.

## Local signs

In `PositiveCharacters.LocalRows`, each term $b$ of row $l$ records a standard module $\rho_b$ and a triple $\tau_b$ with outer orbit $o_b$. The coefficient is
\[
  a(l,b)=n(l,\rho_b)\langle\rho_b,\tau_b\rangle,\qquad
  E(o,l)=\sum_{b\in T_l,\ o_b=o} a(l,b)\gamma_b,\quad\gamma_b>0.
\]
The formal indexing allows several terms above a single orbit. Write $\rho_l$ for the leading module and $o_l$ for the orbit of the specified first term. The hypotheses model the standard character expansion on pp. 155–157. Its integer matrix has leading coefficient one, with strictly smaller exponent norm for each other nonzero coefficient. A nonzero pairing identifies the exponent norms and gives a lower bound on the dimension of the Levi of the triple by that of the standard module. At equal dimensions the orbit has trivial $R$-element and the pairing is strictly positive. The specified first term pairs nontrivially with $\rho_l$ at equal dimensions. The positivity hypothesis at equality models the identity lift, with value $\dim(\xi)/|R(\sigma)|$ in Arthur's normalization.

The first conclusion gives `Triangular` for the individual terms, triviality of the leading orbits and $E(o_l,l)>0$. The order compares exponent norm first and dimension in reverse order second. Thus a nonzero coefficient can occur only at an orbit whose weight is at most that of the row, and it is positive in case of equal weights. Complex inequalities use `ComplexOrder`.

## Product tests

`Products` assumes a nonempty finite set of global indices, local data as above at each place of a finite set $S$, and tests $X_i$ realizing
\[
  \chi_l(X_i)=m_l\prod_{v\in S} E_v(o_{v,i},l),\qquad m_l>0
\]
inside the set. Each $X_i$ kills the weighted terms $c_l\chi_l$ outside it. Global labels can repeat a localization. The second conclusion gives a `PositiveCharacters.OrbitBlock` on exactly these indices and places.

For the supplementary identity, `FamilySystem.Expansion.Distinguished` also decomposes the distinguished member of each $X_i$ into a local and a complementary factor at a chosen place $q\in S$. For the given finite list of supplementary terms with nontrivial $R$-element, each local value on these tests is either identically zero or a scalar times the indicator that a specified nontrivial orbit is $o_{q,i}$. The third conclusion gives an `Expansion.OrbitBlock` with the additional annihilation for every choice of complementary multipliers. This is the separation used on p. 164.

The local classification and pairing properties, the finite choice of indices, the existence of compatible product tests realizing the entries and the identification of supplementary traces on them are all inputs. The statement does not assert the vanishing of the global coefficients by itself.
