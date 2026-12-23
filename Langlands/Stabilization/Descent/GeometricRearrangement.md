# Changing from endoscopic to invariant Levi sums

`GeometricRearrangementStatement` is a conditional summation result
derived from Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VI.6.11, pp. 745–746. It connects the triplet
change of parameters of VI.6.5, the vanishing argument of VI.6.6–10
and the regrouping by stable class. The terms of the two geometric
expansions are supplied at a fixed test function.

## Indices and weights

A `LeviWeylOrbit` consists of a finite group $G$ and subgroups
$H\leq N\leq G$. In the application these are the ambient Weyl group,
the Levi Weyl group, and the stabilizer of the Levi. The set of Levis in
the orbit is $G/N$. Define
$$
 T_w(v)=\sum_{\ell\in G/N}\frac{|H|}{|G|}v(\ell),
 \qquad d_w=[N:H].
$$
Here `total` uses the weight in the two geometric expansions, and
`denominator` is the relative Weyl order of VI.6.5.

Fix a number field and a group with a topology for the global data.
Use the triplet classes $O$, indices $I,K$, maps $p,q$ and the
presentations and transports of `TripletDescentStatement`. In particular,
$p$ maps the indices of VI.6.5 (1) to the classes, while $q$ maps
$(k,y)$ with $y$ a parameter of the Levi series $s_k$ to a class.
$O$ and $K$ are finite, as are the fixed lifts for every $s_k$.
For each $i\in I$ take a Weyl orbit $w_i$ with $d_{w_i}$ equal to
the endoscopic Weyl index of the triplet block at $p(i)$.

## Hypotheses on the evaluated terms

* The terms `left` on $w_i$ are constant with value $f(p(i))$ for
  a function $f$ on $O$. In the second presentation,
  $f(q(k,y))=\sum_o b_k(y,o)$, where `StableTerms` supplies the functions
  $b_k$ on the source classes $o\in S_k$ with finite support for each
  $k,y$. Sharing this function between presentations incorporates the
  representative and weight-system comparisons used on p. 745.
* A finite type $M$ indexes the Weyl orbits $w_m$ on the invariant side.
  Each `RelevantLevi` has a finite family $J_m$ of endoscopic data.
  Their indices $k(m,j)$ give an injection from the disjoint union of
  the $J_m$ into $K$. The ambient Weyl index of $s_{k(m,j)}$ equals
  $d_{w_m}$.
* Outside this image one requires `VanishingData` with a finite index
  type $V$ of places. The barred centre order is nonzero. For each $o$
  an `ArchimedeanExpansion` gives the splitting expression of
  $b_k(\pi_k x,o)$ for every fixed lift $x$. Each family and represented
  coset eventually admits `RegularTests`, including the local induction,
  transfer and detection hypotheses of `AuxiliaryDescentStatement`.
  This applies to terms for a missing Levi or a nonrelevant datum in
  the passage to the second formula on p. 746.
* On the image one requires `Comparison`. For each $m$ there are partial
  class correspondences with finite fibres, distribution values $t_j(o)$
  after transfer, invariant coefficients $a_m(c)$, and a linear evaluation
  $I_m$ on their common complex module. Unmatched transfers are zero.
  The sum of $b_{k(m,j)}(\pi_{k(m,j)} x,o)$ over fixed lifts with
  `iLevi` weights equals $I_m(t_j(o))$ as in the use of VI.4.6.
  `weightedClassSum` of the $t_j$ over each target class $c$ equals
  $a_m(c)$ as in VI.5.4. The terms `right` on $w_m$ all equal
  $\sum_c I_m(a_m(c))$.

Here $\pi_k$ is `LeviSeries.project`. The class and distribution types
in `StableTerms` and `RelevantLevi` are small types in Lean.

## Conclusion

$I$ is finite, each $c\mapsto I_m(a_m(c))$ has finite support, and
$$
 \sum_{i\in I} i(A_{p(i)})\,T_{w_i}(\mathrm{left}_i)
   =\sum_{m\in M} T_{w_m}(\mathrm{right}_m),
$$
where $i(A)$ is `mwCoefficient` of the ambient global data of a triplet
block. This establishes the rearrangement of the expanded sums.
Applying it to Theorem VI.5.10 requires the geometric realizations
and comparisons above, including the identifications with the stable
and invariant distributions.
