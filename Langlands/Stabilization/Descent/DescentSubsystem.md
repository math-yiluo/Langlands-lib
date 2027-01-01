# Restricting the coefficient system at an auxiliary occurrence

`DescentSubsystemStatement` is a consequence of the stable recursions of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.2 and VI.5.4 (pp. 694, 696) and VII.1.10 (2)–(3)
(pp. 768–769), with the localization inputs of VII.1.12 (pp. 772–774).
It isolates the exceptional comparison used at the auxiliary occurrence
in VII.9.7 (p. 932).

Fix a system $S$ at a finite set of places of a number field, a choice
$P$ of parameter data, and an index $i$. The index set of `keep S i` is
$$
\{k\in S.I\mid k=i\ \text{or the triplet at } k
  \text{ is quasi-split and inner}\}.
$$
`root S i` is the retained copy of $i$. `forget` maps an inner index
back to the corresponding inner index of $S$. The family at each retained
index has exactly its old representatives, coefficient data and transfers.
Its lower indices belong to this subset because each endoscopic target
is quasi-split inner. `restrict S i P` keeps the parameters and the
global and local norm maps of these families.

The assertion has four conclusions.

* On every retained inner index the stable coefficients agree with the
  originals, both on classes and on parameters.
* At every retained index the two endoscopic coefficients agree with the
  corresponding originals. All four equalities are equalities of functions
  valued in distributions on the unchanged test space.
* Endoscopic localization for $P$ implies endoscopic localization for its
  restriction, including the vanishing requirement for an unmatched class.
* Exceptional VI.5.4 for the restricted system is equivalent to the class
  equality $A^E_i(O)=A_i(O)$ for every $O$ whose local parameter belongs
  to the exceptional set at $i$ in the original system.

The last conclusion uses the principal term with coefficient one at
inner indices. Thus the exception at $i$ needs no comparison hypothesis
on other non-inner entries of the original system.
