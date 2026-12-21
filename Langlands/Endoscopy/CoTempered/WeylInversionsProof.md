# Transporting the second inversion product

`weylInversions` proves `WeylInversionsStatement`. The private lemma
`inversion_sets` works with one positive set $S$ throughout a path. The
first product is already indexed by positive labels reversed by $a$.
The direct product is indexed by those reversed by $ba$ since the
composite acts by composition. In the second product the conditions are
$a\beta\in S$ and $-ba\beta\in S$. The injective first action carries
$S\cup(-S)$ into itself, hence onto itself by counting. Consequently
$\beta\mapsto a\beta$ gives a bijection onto the positive labels
reversed by $b$. `Finset.prod_bij` uses precisely the factor equality
on signed labels in `Stable`.

For dual weights the transport is identified by evaluating on $ay$, with
$y$ any lattice vector. The inverse signed action gives surjectivity, and
the composite formula follows by evaluation on $bay$. For reduced roots
the transport and composite formula use the signed action itself. Apply
`inversion_sets` to each path and combine the reciprocal lambda product
and epsilon product. Finally the positive and negative sets in either
path are disjoint, so the identity reverses no label. Both products are
then empty and their quotient is one.
