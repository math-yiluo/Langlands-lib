# Normalized residue counts for special unitary groups

For group dimension \(d\) and residue field size \(q\),
`normalizedFiniteGroupOrder` is the point count divided by \(q^d\).
In degree \(n+1\), the dimension of the special unitary group is
\((n+1)^2-1\).

`normalizedFiniteGroupOrder_specialUnitary` substitutes the norm-one
vector formulas into `card_specialUnitarySubgroup`. The powers of
\(q\) have total exponent \((n+1)^2-1\), and the remaining product is
the Euler factor with sign \(-1\). In the split case
`normalizedFiniteGroupOrder_specialLinear` uses the general linear
ordered-basis count and divides by the \(q-1\) possible determinants.
This yields the Euler factor with sign \(1\).
