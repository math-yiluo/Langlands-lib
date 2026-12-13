# From series points to an injective comparison

Let $p$ be prime, $k$ a perfect field of characteristic $p$, and $K/k$ a field
extension with a compatible $k$-algebra structure on the fractional series ring
$C(p,K)$. Write $M(T)$ for the primitive Witt covectors of a finite commutative
$p$-group scheme $T$ over $k$, and put

$$
D(T)=\operatorname{Hom}_{W(k)}(M(T), CW_{\mathrm{ev}}(k)),
$$

where the target consists of the eventually zero Witt covectors of $k$.
`CartierDual.ComparisonPoints p k K` collects the hypotheses on a family
of $C(p,k)$-valued points $a_T(u)$ indexed by $u\in D(T)$ that allow the
projection of `CartierPointDual` to give `HasInjectiveComparison p k` from
`CartierPairingReduction`.

* The constant term is the counit. The points satisfy `HasTrivialPointNorms`
  over $K$, and $a_T(u)=1$ implies $u=0$.
* Addition of forms becomes convolution. For each scalar $c\in k$ and form
  $u$, multiplication by the Teichmüller lift of $c$ gives the series scaling
  associated to a coherent sequence of $p$-power roots starting at $c$.
* `dualF` on forms acts on points by precomposition with coordinate
  Verschiebung and raising coefficients to the $p$-th power. `dualV` acts by
  dilation. Precomposition of a form with pullback along a homomorphism of
  group schemes pushes the associated point forward along that homomorphism.

## Proof of the comparison

`ComparisonPoints.comparison` maps $u$ to `dualCovector` of $a_T(u)$ in
$M(T^D)$. The convolution and scaling formulas for `dualCovector` first give
additivity and compatibility with Teichmüller scalars. If $p^n$ kills $T$,
`pow_smul_eq_zero_of_group_nsmul_eq_zero` implies that $p^n$ kills $M(T)$
and hence $D(T)$ by linearity of the forms.

To prove compatibility with an arbitrary Witt scalar $w$ on a form killed by
$p^n$, induct on $n$. The case $n=0$ has zero input. For the successor step,
the first term of the Teichmüller series gives $w=pz+[w_0]$. Additivity
splits the two summands. The induction hypothesis applies to $z$ acting on
$pu$, and multiplication by $p$ commutes with any additive map.

`ComparisonPoints.hasInjectiveComparison` now proves injectivity by testing
for a zero image. The norm condition and `eq_one_of_dualCovector_eq_zero`
force the associated point to be the identity, so the form vanishes.
The two operator identities follow from `dualCovector_frobenius` and
`dualCovector_dilate`. The naturality identity follows from `dualCovector_comp`.
The theorem takes a family satisfying the stated hypotheses as input.
