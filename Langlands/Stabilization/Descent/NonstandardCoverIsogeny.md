# The rational isogeny on simply connected derived covers

`NonstandardCoverIsogenyStatement` isolates the rational lattice argument
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.3, p. 925, and VII.9.5, p. 929. It applies to a nonstandard
`LeviTriple` $L$ on pinned groups $M,N$ over a field. These groups may have
central tori.

Let $X:A\to M$ and $Y:B\to N$ be simply connected derived covers with
the torus and root identifications of `DiagramDerivedCover`. Assume that
both bijections of root indices identify the chosen simple bases. Write
$X_I,Y_I$ for those bijections and $X_*,Y_*$ for the induced linear maps
on rational cocharacters.

There is a unique `Isogeny` of the based data of $A,B$ whose cocharacter
map $p$ satisfies
$$
    Y_*p=L.j_* X_* .
$$
Here `Isogeny` is the rational comparison with transposed character map
and preservation of root and coroot lines, including simple lines.
For each root $i$ of $B$ put $k=X_I^{-1}\tau_L Y_I i$. The two maps obey
$$
   p(k^\vee)=b_L(Y_I i)i^\vee,\qquad p^*(i)=b_L(Y_I i)k .
$$
These signed identities keep the original positive factors. This statement
concerns the rational maps. The rational chambers and the actions on the
cover data enter separately in forming a nonstandard triple.
