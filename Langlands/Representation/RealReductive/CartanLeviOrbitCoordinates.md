# Cartan orbit functions in Levi coordinates

For \(H=T A_0\) and \(h=t\exp(Y)\), `cartanLevi_centralizer_iff` uses centrality of the split component in the Levi group to relate the centralization conditions for \(H,h\) and \(T,t\). If the conditions fail, both descended orbit functions vanish by definition. Continuity of the descended orbit function for continuous \(f\) follows from the open quotient map to the space of left cosets.

At the coset \(Hmnk\), put \(b=m^{-1}tm\exp(Y)\) and \(z=b^{-1}\) in the full Levi subgroup. The equality
\[
  n^{-1}bn = L_z(n^{-1})^{-1}b,\qquad L_z(u)=z^{-1}uzu^{-1},
\]
then expresses \(f(k^{-1}n^{-1}bnk)\) as the Levi orbit function at \(Tm\) for the corresponding translate of \(f\). The proof computes the conjugate of \(h\) by \(m\) first, using that \(m\) commutes with \(\exp(Y)\).

This identity is the group calculation for the change of variables in Wallach, *Real Reductive Groups I* (1988), Lemma 7.4.9 and 7.4.10 (1), printed pp. 249–250.
