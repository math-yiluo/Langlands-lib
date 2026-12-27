# Real linear forms on the ordinary logarithmic image

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3,
pp. 56–57, uses rapid decrease of local coefficients in the height
variable. Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.1.7, p. 951, (1) and (3), formulate the
Schwartz condition using these coefficients, and VIII.4.4, p. 978,
(6), applies it to the epsilon class. The following comparison
concerns the height variable alone.

Let $M$ be connected reductive over a nonarchimedean local field,
with the identity twist. Write $D$ for its full logarithmic height
image, $L\subset\mathbb R^r$ for `valuationLattice M`, and
$e:D\to L$ for `ordinaryLogEquiv`. Here $r$ is the rank of the
rational valuation image. `ordinaryHeightBasis` pulls the standard
integer basis of $L$ back along $e$.

`ordinaryLogEquiv_rapid` proves that for $a:D\to\mathbb C$ the
following are equivalent.

* For each real linear form $t$ on the space of real functions on
  fixed characters and each natural number $k$, the numbers
  $|t(x)|^k |a(x)|$ are bounded on $D$.
* For each natural number $k$, the numbers
  $(1+\|y\|)^k |a(e^{-1}y)|$ are bounded on $L$.

## Extending the forms

The first ambient space need not be finite dimensional. Every
logarithmic coordinate lies in $c\mathbb Z$, where $c=-\log q$
and $q>1$ is the residue cardinality. For a finite integrally
independent family $v_i$ with this property, suppose that
$\sum_i a_i v_i=0$ with real coefficients and $a_j\ne 0$.
Choose a rational linear functional $d:\mathbb R\to\mathbb Q$
nonzero on $a_j c$. Writing each coordinate as $n_i c$ in that
coordinate's equation and applying $d$ gives
$\sum_i n_i d(a_i c)=0$. Multiplying by $c$ gives a nontrivial
rational relation on the family, contradicting rational independence
by extension of scalars from $\mathbb Z$. This proves
`real_independent_of_cyclic`, applied to heights in
`heightImage_real_independent`.

For an integral basis that is real independent, `extend_height_form`
first prescribes the values of an additive form on the real span of
the basis and then extends to the ambient real vector space.
Agreement on the integral basis gives agreement on the subgroup.
`rapidlyDecreasing_reindex` applies this to a linear form pulled back
by an additive equivalence. Apply it in both directions using the
two bases, then use `rapid_iff_linear` on $L$.

Finally `ordinaryLogEquiv_moments` uses discreteness of the standard
lattice and `Rapid.moments` to sum $|a(x)|(1+\|e(x)\|)^k$ over $D$.
Order zero gives `summable_of_height_decay`.
