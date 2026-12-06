# Reduction of parabolic and parahoric double cosets

Waldspurger uses the double cosets of the standard parabolic \(P_B\)
and the parahoric \(J_C\) in the constant-term calculation in
*Sur les intégrales orbitales tordues pour les groupes linéaires :
un lemme fondamental*, IV 3 (i) (printed p. 863). The same double
cosets index a basis of the \(J_C\)-fixed vectors in an induced
model whose covariance character is trivial on \(P_B \cap K\):
restriction to \(K\) identifies these fixed vectors with the
complex-valued functions on the double-coset set. In the Steinberg
calculation of V 9 (printed p. 874) the summands are the normalized
inductions of \((\delta^G_{P(\lambda)})^{1/2}\) (normalized induction
as in V 4, printed pp. 868–869). This character is generally
nontrivial on \(P(\lambda)\) but trivial on \(P(\lambda) \cap K\),
and there the parahoric \(J_C\) is the Iwahori subgroup \(I\).

`parabolicParahoricDoubleCosets` obtains integral representatives by
Iwasawa decomposition. If two integral representatives differ by a
parabolic factor on the left and a parahoric factor on the right, the
left factor is also integral. Reduction gives the corresponding
relation between the two parabolic double cosets over the residue
field. Conversely, an entrywise lift preserves the zero entries below
the blocks of the left parabolic. After that lift, the right factor
reduces into the right parabolic, which identifies it as an element
of \(J_C\).

`parabolicParahoricRepresentative_bijective` composes this equivalence
with the finite Bruhat parametrization. The integral lifts of the
inverse minimal permutation representatives therefore parametrize
the original double cosets.
