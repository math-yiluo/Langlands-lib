# First-order split character calculation

## Monomials in principal units

Let \(C\) be a commutative ring and \(J,L\) ideals of \(C\) with
\(J^2\subseteq L\). Write
\[
P_J=\{w\in C^\times : w-1\in J\}
\]
for the subgroup of principal units of \(J\)
(`WeilCongruence.principalUnits J`); it can be smaller than \(1+J\), since
an element of \(1+J\) need not be a unit of \(C\).
`WeilCongruence.prod_zpow_sub_one_sub_sum_mem` states that for finitely
many \(w_i\in P_J\) and integers \(n_i\) of either sign
\[
\prod_i w_i^{n_i}-1-\sum_i n_i\,(w_i-1)\ \in\ L .
\]
The proof applies the group homomorphism `principalUnitDifference J L h`,
\(P_J\to\bigl(J/(J\cap L),+\bigr)\), \(w\mapsto[w-1]\), to the product
and to each integral power, and reads the resulting equality of classes as
membership of the error in \(L\).

## Characters of a split torus

`splitTorus.characterValue_sub_one_sub_infinitesimal` concerns the split
torus \(\mathbf G_m^I\) over a field \(k\), a ring homomorphism
\(f\colon C\to k\) and ideals \(J^2\subseteq L\) of \(C\). Let \(x\) be a
\(k\)-point whose coordinates are the images \(f(w_i)\) of principal units
\(w_i\in P_J\), and \(v\in k^I\) with \(v_i=f(w_i-1)\). For every character
\(\chi\) of \(\mathbf G_m^I\) there is \(z\in L\) with
\[
f(z)=\chi(x)-1-d\chi(v),
\]
where \(d\chi(v)\) is the coefficient of \(\varepsilon\) in the value of
\(\chi\) at the infinitesimal point `splitTorus.infinitesimalPoint I k v`.
With exponents \(n=\)`characterLatticeEquiv k I χ`, the point value is the
monomial \(\prod_i f(w_i)^{n_i}\)
(`splitTorus.characterValue_characterLatticeEquiv_symm`)
and the infinitesimal coefficient is \(\sum_i n_i v_i\)
(`splitTorus.characterValue_infinitesimalPoint`); the element \(z\) is the
error of the previous section.

## Depth bounds over the separable closure

Let \(F\) be a nonarchimedean local field of either characteristic,
\(\Omega\) its fixed separable closure and \(\nu\) the additive valuation
`algebraicExtensionAddValuation F Ω`, normalized so that a uniformizer of
\(F\) has value \(1\). `splitCharacter_difference_depth` states: for
\(0<r\), \(s\le 2r\), a finite index type \(I\) (possibly empty), an
\(\Omega\)-point \(x\) of \(\mathbf G_m^I\) over \(\Omega\) with
\(\nu(x_i-1)\ge r\) for all \(i\), and \(v_i=x_i-1\), every character
\(\chi\) satisfies
\[
\nu\bigl(\chi(x)-1-d\chi(v)\bigr)\ \ge\ s .
\]
The proof takes \(C\) to be the integers of \(\Omega\)
(`sepClosureIntegers F`) and the ideals \(J_t=\{c:\nu(c)\ge t\}\) at
\(t=r,s\); the bound \(s\le 2r\) gives \(J_r^2\subseteq J_s\). Since
\(r>0\), each coordinate \(x_i\) has value \(0\) and is the image of an
element of \(P_{J_r}\) (`mem_addValuationUnitFiltration_of_pos`).

## Source

This is the first-order formula behind the split case of the proof of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
B.6.9, printed pp. 673–674 (PDF pp. 704–705): the map \(1+x\mapsto x\)
induces \((1+\mathfrak m^r)/(1+\mathfrak m^s)\simeq\mathfrak m^r/\mathfrak m^s\)
for \(r<s\le 2r\), tensored with the cocharacter lattice. The formula above
is this map read on an arbitrary character, with the valuation of
\(\Omega\) extending the normalized valuation of \(F\). Literature ID
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
