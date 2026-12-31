# Computing all three class values

`dihedralAgreement` proves [`DihedralAgreementStatement`](DihedralAgreement.md).
It compares the class sum in Arthur §3.3, p. 143, (3.3.9)–(3.3.10)
with the split type (a) formulas in Labesse–Langlands, Proposition 6.7,
pp. 774–775, with $d(\pi)=1$. The proof assumes
`DihedralValidationStatement`, `DihedralRestrictionStatement` and the
component results in `ValidationLemmas`.

## Identifying the counts

Apply the validation hypothesis to the diagram. It gives the class
expansions and identity, the support of the contributing classes,
the coefficient $1/4$, a labelling $l$ of the discrete parts and
multiplicities $m$ counted by that labelling. For each tuple $b$,
`Counts` expresses $m_b$ as the sum of the multiplicity-space dimensions
over the finite fibre $l^{-1}(\mathrm{some}\ b)$. By `Presents` these
same numbers are the coefficients of the invariant form on products.

Use the separation and products lemmas again to obtain a labelling
with the single-copy trace formula. Both labellings assign $b$ to a
part precisely for visibility and occurrence of all entries of $b$.
Hence `sameLabels` identifies them, including the unlabelled parts.
The restriction hypothesis now applies with `CopyProducts` and `Counts`
for this same $l$. It gives $m_b=(1+\epsilon_b)/2$, where $\epsilon_b$
is the product of the local signs. The two equivalences supplied by
validation therefore give `SignRule` and the torus weights $2\epsilon_b$.
Each positive tuple has one isotypic part of multiplicity one, and each
negative tuple has none.

## Evaluating products

For any product, `evaluate` first identifies the invariant value with
the discrete sum by substitution. For every torus match the sum over
the two inverse classes is

$$
 \sum_b 2\epsilon_b\prod_v\operatorname{tr}\pi_{v,b_v}(h_v)=2A .
$$

Here `signed` expands the product $A$ of local signed sums using
`Fintype.prod_sum`. Only the sum of the two torus values is determined.
Take a simultaneous match at the level by `exists_levelMatching`.
Every class in the support at that match has a nonzero evaluation,
so `Pair.SoleFibre` gives `Pair.Only` on this family.
Thus `dihedralClass` with `sl2Coefficient` applies.
It identifies the discrete sum with $(U+A)/2$ for the unsigned
product $U$. Its equivalence at torus sum $2A$ gives the stable value
$U/2$. Finally $(U+A)/2=U/2+(1/4)(2A)$ gives the class identity for
every match at the chosen torus.
