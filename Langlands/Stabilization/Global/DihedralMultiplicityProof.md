# Counting isotypic copies by isolating local tuples

`dihedralMultiplicity` proves `DihedralMultiplicityStatement`. The proof
uses the ordinary trace splitting and the isotypic trace expansion in
the Library. It derives the counts before considering the sign rule.

## From a class coefficient to a sum over parts

Apply `heckeSplit` at the specified level and radius with the identity
map on classes. The invariant class expansion comes from
`invariant_expands`. Regrouping classes by the identity preserves every
coefficient. The hypothesis on proper selections kills the remainder
in the comparison, and the main term is the trace of the compression
to the discrete fibre. Thus `HeckeDiscrete.fibreTrace` gives, for every
level test $u$, a convergent sum with value the invariant coefficient
at $c$,

$$
  I_c(u)=\sum_a p(a)\chi_a(u).
$$

Here $p(a)$ is the dimension of the multiplicity space and $\chi_a$ is
the trace on one copy. The counted discrete spectrum hypothesis gives
$p(a)>0$ by `HeckeDiscrete.mult_pos`.

## Recovering the counts

For a tuple $b$, choose local tests that separate its entries from all
other labels at their respective places. The ordinary twist preserves
the level, so `jointTensor` realizes this product as a level test.
The product trace is one at $b$ and zero at any other tuple, since a
different tuple differs at some place. On every part labelled by $b$
the summand is therefore the positive integer $p(a)$. Summability implies
that the summands have norm less than one off a finite set. Consequently
the whole fibre $L_b$ of the label $b$ is finite.

Set $m(b)=\sum_{a\in L_b}p(a)$. For an arbitrary product $h$ at the
level, the sum supported on $L_b$ has value $m(b)$ times the product
trace at $b$. Take the finite sum over tuples. The resulting summand is
$p(a)\chi_a(h)$ by single-copy factorization, including the vanishing
for unlabelled parts. Uniqueness of sums proves the required expansion.
Testing any two expansions on each isolating product gives equality of
their coefficients.

Finally, $|L_b|\leq m(b)$ by positivity. A count of one forces a
singleton with multiplicity one, and a count of zero forces the empty
set. Conversely these fibres give precisely those counts. Applying this
argument according to the product of the local signs proves the stated
equivalence with `SignRule`.
