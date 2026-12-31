# Proof of the signed test criterion for split type (a)

`dihedralValidation` proves `DihedralValidationStatement` using the
results listed in `ValidationLemmas` as hypotheses. The criterion is a
finite sum argument applied to the comparison in `DihedralWeights`
and the split type (a) multiplicities in Labesse and Langlands,
*L-indistinguishability for SL(2)*, Proposition 6.7.

## Recovering the coefficients

Apply the weights lemma to the ordinary diagram and its inputs to
obtain the class expansions and the identity relating them. For the
chosen pair, `support` unpacks the Galois realizations and applies the
fibre lemma to exclude other contributions above the class. Unitarity
and inequivalence give local separation by the separation lemma. The
products lemma then labels the visible isotypic parts by tuples from the
individual local occurrences and gives the trace on one copy. The
multiplicity lemma supplies the sums $m_b$ of multiplicity dimensions,
their invariant expansion and the equivalence of $m$ agreeing with the
predicted multiplicities and `SignRule`. Applying the weights lemma to
this expansion gives the stable and torus coefficients as well as the
equivalence with their prescribed values on all products.

## Constructing the test

`localForm` proves linearity of each local trace by integrating the
action on vectors and applying additivity and homogeneity of the
trace on trace class operators. For the isolating tests $g_{v,i}$
given by separation, `signedProduct` takes

$$
 h_v=\sum_i\epsilon_{v,i}g_{v,i}.
$$

Linearity and the Kronecker delta evaluations give local traces
$\epsilon_{v,j}$, hence product traces $\epsilon_b$. The ordinary
twist preserves the product, so `jointTensor` puts it at the required
level. Admissibility gives a match by `exists_levelMatching`.

## Equality in the bound

For any such match the torus expansion gives the sum of inverse class
evaluations

$$
 x=\sum_b 2(m_b-m_{rb})\epsilon_b
   =4\sum_b m_b\epsilon_b.
$$

Indeed `sharp` changes variables by the involution $r$ and uses
$\epsilon_{rb}=-\epsilon_b$. The same permutation shows that the sum
of the real parts of the signs is zero. Thus the gap
$2\sum_b m_b^2+N-\operatorname{Re}x$, with $N$ the number of tuples,
is the sum of

$$
 2m_b^2+1+\epsilon_b-4m_b\epsilon_b
 =\begin{cases}
  2(m_b-1)^2&\epsilon_b=1,\\
  2m_b^2+4m_b&\epsilon_b=-1 .
 \end{cases}
$$

These are the only cases since the local signs square to one.
`pointwise` uses $m_b\geq0$ to show that each term is nonnegative
and vanishes precisely at the predicted multiplicity. Equality of the
finite sums is therefore equivalent to agreement at every tuple.
The two equivalences above identify this with `SignRule` and with the
stable and torus formulas on all products. No equality for a particular
packet is assumed or deduced from the bound alone.
