# Proof of the character comparison

`Langlands.Stabilization.Ordinary.Local.approximationCharacters` proves
`ApproximationCharactersStatement` for the restricted product in
Arthur, *A stable trace formula III*, §8, pp. 117–120.

## The hypotheses

The statement replaces the arithmetic of Arthur's setting by hypotheses
on abstract groups. Each one is used at a single point of the proof.

* Each \(K_i\) is open in \(G_i\). In the application \(K_v=\dot R_v\)
  is the maximal compact subgroup of \(\dot T(\dot F_v)\) for
  \(v\notin V\), which is open. With the restricted product topology
  this makes the subgroup \(B\) below open in \(Y\). The proof uses this
  only for the continuity of the extension.
* Every \(y\in Y\) agrees modulo \(\prod_i K_i\) with the second
  coordinate of an element of \(D\). This is the decomposition (8.1),
  \(\dot T(\mathbb A)=\dot T(\dot F)\,\dot T(\dot F_V)\,\dot R^V\)
  on p. 117, read in \(X\times Y=\dot T_V\times\dot T(\mathbb A^V)\)
  with \(D\) the diagonal rational points. The proof uses it only to
  choose the elements \(d(y)\) in the extension.
* The set \(W\) is where boundedness is imposed. The first section
  below shows that the three triviality conditions on \(\varphi\)
  amount to triviality on \(D\) and on \(\{1\}\times B\). Here
  \(\{1\}\times B\) is the group \(\dot R^V_W\,\dot T(\mathbb A^W)\) of
  (8.4), so \(S\) is the subgroup (8.4) and \(\overline S\) is
  \(\dot T_{V,W}\).

Thus the admissible characters are the characters of
\(\dot T(\mathbb A)/\dot T(\dot F)\) trivial on
\(\dot R^V_W\,\dot T(\mathbb A^W)\), and the theorem identifies them with
the characters of \(\dot T_V/\dot T_{V,W}\) by restriction to \(X\). This
is the annihilator statement on pp. 119–120 before the Langlands
correspondence for tori is applied. The Lean proof does not use that
correspondence. Arthur obtains the converse inclusion from the duality
between the embedding of \(\dot T_w\) and local restriction. Here the
explicit extension formula below replaces that step.

## Triviality on the bounded subgroup

Write \(B\) for the subgroup of \(Y\) bounded at \(W\). A character
trivial on \(\prod_i K_i\) and on every \(G_i\) for \(i\notin W\)
is trivial on \(B\). In fact, for \(y\in B\) the set of indices where
\(y_i\notin K_i\) is finite. Induct on a finite set containing those
indices. At a place in \(W\) the coordinate already belongs to \(K_i\).
At any other place divide by the element supported there with value
\(y_i\). This preserves the character value and reduces the set under
consideration. The reverse implication follows from the inclusions
of the individual subgroups in \(B\).

## Descent

Suppose \(\varphi\) is trivial on \(D\) and on \(\{1\}\times B\).
For any \((x,y)\in D\) with \(y\in B\), one has
\(\varphi(x,1)=\varphi(x,y)=1\). Thus the restriction to \(X\)
kills \(S\). Its kernel is closed, so it also kills \(\overline S\).
Use the quotient homomorphism and quotient topology to descend this
restriction. Surjectivity of the projection gives uniqueness.

## Extension

Given \(\chi\) on \(Q\), set \(f=\chi\circ q\). By (8.1) choose
\(d(y)\in D\) with \(y/d(y)_2\in B\). Define
\[
  \varphi(x,y)=f(x/d(y)_1).
\]
Any other permissible choice differs by an element of \(D\) whose
second coordinate belongs to \(B\). Its first coordinate lies in
\(S\), so the formula is independent of the choice. Taking a product
of permissible choices proves multiplicativity. Taking \(d=1\) on
\(X\times B\) gives agreement there with \(f\) on the first coordinate.
The restricted product topology makes \(B\) open, which proves continuity
at the identity and hence everywhere. Taking \(d=(x,y)\) for points
of \(D\) gives triviality on \(D\). Finally, the decomposition
\[
(x,y)=(x/d(y)_1,1)(1,y/d(y)_2)d(y)
\]
forces this formula for any extension with the stated triviality.

## Assembly

The theorem first rewrites admissibility as triviality on \(D\) and on
\(\{1\}\times B\), using the first section. The first assertion of the
statement is then the descent, and the second is the extension applied
to \(f=\chi\circ q\). The function \(f\) is trivial on the first
coordinate of every point of \(D\) whose second coordinate lies in
\(B\), since such a coordinate lies in \(S\).
