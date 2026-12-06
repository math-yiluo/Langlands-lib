# Inversion roots of permutations and length additivity

This module collects the combinatorics of permutations of `Fin n` that
the standard intertwining integrals on \(\mathrm{GL}_n\) use: the roots
of the unipotent group \(U\cap wU^-w^{-1}\) over which such an integral
runs, how these roots behave for a length-additive product
\(w_1w_2\), and the simple reflections. The length of a permutation is
the Library's `permutationInversionCount n w` (module
`Langlands.Group.GL.UpperBruhatFiltration`), the number of pairs
\(i<j\) with \(w(j)<w(i)\). All results are elementary facts about the
symmetric group (see for instance Bourbaki, *Lie groups and Lie
algebras*, Ch. VI, §1.6); the module proves them directly by counting.

## Reversed pairs and the length of a product

`reversedPairs x` is the set of ordered pairs \((a,b)\), \(a\ne b\),
whose order \(x\) reverses: \(a<b\iff x(b)<x(a)\). It is symmetric
(`swap_mem_reversedPairs`) and contains each inversion of \(x\) twice,
once in each order (`card_reversedPairs`:
\(|R(x)|=2\,\ell(x)\)).

`transportedReversedPairs x y`, written \(y^{*}R(x)\), is the set of
pairs \((a,b)\) with \((y(a),y(b))\in R(x)\): the inverse image of
\(R(x)\) under \((a,b)\mapsto(y(a),y(b))\). It has as many elements as \(R(x)\)
(`card_transportedReversedPairs`). Since a pair is reversed by \(xy\)
exactly when it is reversed by one but not both of \(y\) and the
transport of \(x\) along \(y\) (`mem_reversedPairs_mul`), one obtains
the counting identity `card_reversedPairs_mul_add`:
\[
|R(xy)|+2\,|R(y)\cap y^{*}R(x)| = |R(y)|+|R(x)|.
\]
Consequences:

- `permutationInversionCount_inv`: \(\ell(w^{-1})=\ell(w)\), by the
  bijection \((a,b)\mapsto(w(a),w(b))\) from \(R(w)\) to \(R(w^{-1})\);
- `not_mem_reversedPairs_of_add`: if \(\ell(xy)=\ell(x)+\ell(y)\), a
  pair reversed by \(y\) is carried by \(y\) to a pair not reversed by
  \(x\) (the intersection in the identity is empty).

## Roots of the intertwining integral

`IsInversionRoot w (i, j)` means \(i<j\) and \(w^{-1}(j)<w^{-1}(i)\).
With the convention of the Library's permutation matrices, which send
the basis vector \(e_j\) to \(e_{w(j)}\), these are the positions
\((i,j)\) of the root subgroups of \(U\cap wU^-w^{-1}\), where \(U\) is
the upper unipotent and \(U^-\) the lower unipotent subgroup; they are
the positive roots made negative by \(w^{-1}\).

- `card_isInversionRoot`: there are \(\ell(w)\) of them (via
  \(\ell(w^{-1})=\ell(w)\)).
- `lt_of_isInversionRoot_of_add`: for a length-additive product
  \(w_1w_2\), the permutation \(w_1\) preserves the order of the two
  entries of every root of \(w_2\).
- `isInversionRoot_mul_iff`: for a length-additive product, the roots
  of \(w_1w_2\) are the roots of \(w_1\) together with the
  \(w_1\)-translates \((i,j)\) of the roots \((w_1^{-1}i,w_1^{-1}j)\)
  of \(w_2\). The proof applies `mem_reversedPairs_mul` to
  \((w_1w_2)^{-1}=w_2^{-1}w_1^{-1}\), whose length additivity follows
  from \(\ell(w^{-1})=\ell(w)\).

This is the root-level form of the factorization
\(U_{w_1w_2}=U_{w_1}\cdot w_1U_{w_2}w_1^{-1}\) of the unipotent groups
\(U_w=U\cap wU^-w^{-1}\) for length-additive products, which the module
`Langlands.Group.GL.InversionUnipotentHaar` realizes on coordinates.

## Simple reflections

`simpleReflection k k'` is the transposition `Equiv.swap k k'`. It is
the simple reflection \(s_k\) when \(k'=k+1\), and the results below
assume this. Its reversed pairs are then \((k,k')\) and \((k',k)\)
(`mem_reversedPairs_simpleReflection`), so it has length one
(`permutationInversionCount_simpleReflection`).
`permutationInversionCount_mul_simpleReflection` shows that a right
descent \(w(k+1)<w(k)\) satisfies \(\ell(ws_k)+1=\ell(w)\): in the
counting identity for \((ws_k)\cdot s_k\) the intersection is empty
because \(s_k\) reverses only the pair \(\{k,k+1\}\), whose image
under \(s_k\) the permutation \(ws_k\) does not reverse, since \(w\)
does.

`permutationInversions_adjacentSwap` gives the singleton inversion set of an adjacent transposition.
