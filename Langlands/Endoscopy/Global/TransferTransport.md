# Transport of transfer and stable linear functionals

This is a linear algebra consequence of the matching construction of
Arthur, *A stable trace formula I*, §4, pp. 61–65. It isolates how local
comparisons between matching conditions extend to the restricted tensor
product. It allows the source and target families and exceptional sets to
change.

A `TestMap` consists of local linear maps carrying the kernel of all orbital
evaluations into the corresponding kernel and taking reference tests to
reference tests almost everywhere. Quotient lifting gives `localQ` and the
same reference property on classes. `finite` and `finiteQ` tensor the
maps over a finite set. `adelic` and `adelicQ` are their restricted tensor
products, including any necessary enlargement of the finite stage. Both
constructions commute with taking orbital classes.

`M.Transports N U W` asks that local matches for $M$ give local matches
for $N$ under the maps $U,W$. Assume the local existence, determination
and reference matching hypotheses for both families. For a source class
choose a test and a local match. The two local graph criteria show that
applying the induced target map after local transfer gives the same class
as applying local transfer after the source map. Functoriality of the
finite and restricted tensor products gives the corresponding identities
for the transfer maps. The graph criteria now transport matching of
arbitrary tests at each level.

Finally, `transpose` precomposes a linear functional on the new stable
quotient with these maps. With $T_M,T_N$ denoting transfer on classes,
\[
  (s\circ T_N)\circ U = (s\circ W)\circ T_M.
\]
This also holds for any stable distribution represented by such a
functional. No continuity assertion for the algebraic dual is required.
