# Multiplicity at a single matching class

This is a refinement of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4(1)–(2), p. 153. `SurvivingClasses` indexes the
surviving twists by \(y\in\operatorname{Fin}(n)\), with \(n>0\).
The rational class index \(x\) depends on \(y\). Write \(q=(y,x)\).
For a [descent family](MatchingFibres.md) the hypotheses specify
the index \([I_y:N_y]=n\) and give a matching label \(r(q)\) and
an element \(g_q\) of the Levi such that
\[
  \phi(q)=g_q^{-1}\delta_{r(q)}g_q.
\]
The same conjugation must carry the connected centralizer to
\(Z_G(\phi(q))\cap N_y\). A matching class omitted by the labels
must miss the twisted unit under all conjugations.

`map_full` transports the full centralizer by the right conjugation
law. The split subgroup and commutativity hypotheses of
[InducedRegular](InducedRegular.md) imply that the full centralizer of
the original representative lies in the Levi. Conjugating this
inclusion and using invariance of relative index under injective maps,
`index_eq` identifies
\[
  e(q)=[Z_M(\phi(q)):Z_G(\phi(q))\cap N_y]
\]
with the component divisor in the original summand.
`missed_integral` uses the unit test to annihilate omitted classes.

For \(T(r)\) the normalized `transferTerm`, `fibre` proves
\[
  T(r)=n^{-1}\sum_{q:r(q)=r} e(q)\,T(r(q)).
\]
It applies [matching regrouping](MatchingRegrouping.md) with the
transfer factor set to zero away from \(r\). Separation of the
original representatives identifies the label of each term.
The result retains every individual class for subsequent refinement
on the Lie side. The construction of the surviving twists and
the index hypothesis are geometric inputs.
