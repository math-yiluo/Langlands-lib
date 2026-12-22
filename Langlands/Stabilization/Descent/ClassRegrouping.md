# Regrouping transferred terms by stable class

`ClassRegroupingStatement` isolates the last change of summation for a
fixed Levi in Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VI.6.11, printed pp. 745–746. The class convention
is that of VI.5.1, p. 693, and the weights are those of VI.5.4, p. 696.

Over a number field, take a finite family of `LeviSeries` $s_k$ over a
group with a topology. Each set $X_k$ of fixed lifts is finite. Write
$i_k$ for `mwCoefficient` of its global Levi data and $i_{k,x}$ for
`iLevi` of the ambient datum at the projection of $x$ and the endoscopic
Levi datum. The ratio of Weyl orders of the fixed Levi and ambient group
is external to this calculation.

The types $S_k$ and $C$ index the endoscopic and ambient stable classes.
`ClassCorrespondence` supplies a partial map $p_k:S_k\to C$ with finite
fibres. It records the properties needed from the correspondence over
$F_V$. The construction of that correspondence is separate. `fibreSum`
sums over the finite union at $c$, giving zero for an empty fibre.

Let $A$ be a complex module and $I:A\to\mathbb C$ a linear evaluation.
The terms $t_k(o)$ in $A$ are supplied after transfer. For a maximal
datum in the quasi-split inner case one uses the stable term itself,
as in the remark of VI.5.4. Assume $t_k(o)=0$ if $p_k(o)$ is undefined.
`weightedClassSum` is the vector
$$
  H(c)=\sum_k i_k\sum_{o\,:\,p_k(o)=c}t_k(o).
$$
This operation on the given terms does not construct transfer or the
stable coefficients.

Suppose the evaluated stable terms $b_{k,x}(o)$ have finite support in
$o$ for each $k,x$. The hypothesis
$$
  \sum_{x\in X_k} i_{k,x} b_{k,x}(o)=I(t_k(o))
$$
is the classwise comparison used on p. 746 when applying VI.4.6.
Then $c\mapsto I(H(c))$ has finite support and
$$
  \sum_k i_k\sum_{x\in X_k} i_{k,x}\sum_{o\in S_k} b_{k,x}(o)
  =\sum_{c\in C} I(H(c)).
$$
Neither the class types nor the support of the entire vector family
$t_k$ need be finite. Identifying $H$ with the invariant coefficients
by Theorem VI.5.4 is a subsequent step.
