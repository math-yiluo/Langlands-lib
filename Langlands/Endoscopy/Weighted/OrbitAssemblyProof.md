# Finite sums of orbital integrals with modified weights: proofs

The module `Langlands.Endoscopy.Weighted.OrbitAssemblyProof` proves
[`OrbitAssemblyStatement`](OrbitAssembly.md) as `Unramified.orbitAssembly`.
It is the conjunction of two clauses, both proved here:

* `CorrectedComparisonStatement` is `Unramified.correctedComparison`;
* `AssemblyLimitStatement` is `Unramified.assemblyLimit`.

The argument is the one on the page of the statement, after
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–196, and Arthur, *The local behaviour of weighted orbital
integrals*, §5, Lemmas 5.3–5.4, and §6, (6.4)–(6.5). It uses the following
proved results of the Library:

* `ChamberWeight.signedLevi : SignedLeviStatement` from
  [LeviWeightProof](LeviWeightProof.md), the regrouping of a modified weight
  by intermediate Levis;
* `Unramified.extremalLimit : ExtremalLimitStatement` from
  [ExtremalHeightsProof](ExtremalHeightsProof.md);
* the facts on successive integrals `Successive`, `Successive.const_mul`,
  `triple_const_mul`, `triple_sum`, `triple_congr`,
  `OrbitChart.integrableAt_iff` and `OrbitChart.orbital_apply` from
  [OrbitDeformationReduction](OrbitDeformationReduction.md);
* `compactValue_of` from [UnitRealizationReduction](UnitRealizationReduction.md),
  instantiated with `compactTermsReduction` and `splitRadius` from
  [LocalDeformationReduction](LocalDeformationReduction.md) and the estimate
  clause of `logCharts` from [LogChartsProof](LogChartsProof.md), as in
  `radicalLimit` of [RadicalTermsProof](RadicalTermsProof.md).

## Two facts on successive integrals

`Successive dy dx du f` is the successive integrability of $f(y,x,n)$ in
$n$, then $x$, then $y$, the order of `OrbitChart.IntegrableAt`.

* `Successive.congr`: if $f$ is successively integrable and $f=g$ almost
  everywhere in $n$, for almost every $x$, for almost every $y$, then $g$ is
  successively integrable. At the inner stage this is `Integrable.congr`. At
  the two outer stages the integrals over the inner variables agree almost
  everywhere by `integral_congr_ae`, and `Integrable.congr` applies again.
* `Successive.sum`: a sum over a finite index type of successively
  integrable functions is successively integrable. Because the index type is
  finite, the integrability of all summands holds simultaneously almost
  everywhere at each stage. The inner stage is `integrable_finsetSum`. For
  almost every $y$ and almost every $x$, `integral_finsetSum` turns the inner
  integral of the sum into the sum of the inner integrals. So the middle
  function agrees almost everywhere with a finite sum of integrable
  functions. In the same way the double integral of the sum is, for almost
  every $y$, the sum of the double integrals, which settles the outer stage.

## The comparison

Let the chart $C$, the Levi data $A$ and the weight $v$ be as in
`CorrectedComparisonStatement`, with `A.Corrects v` and eventual
integrability of every intermediate weight. Write $\mathrm{pull}_b$ for
`C.pull b`, $c_L(b)$ for `(A.coefficient L).value b` and $w_L$ for
`A.weight L`.

*Pointwise identity.* For $b$ near one in general position, almost
everywhere in $y$, then $x$, then $n$,
$$
\sum_L c_L(b)\,\mathrm{pull}_b(y,x,n)\,w_L(b,x,n)=\mathrm{pull}_b(y,x,n)\,v(b,x,n).
$$
If $\mathrm{pull}_b(y,x,n)=0$ both sides vanish. Otherwise `Corrects`
gives heights $H$ with $-H$ positive orthogonal, such that the intermediate
heights $G_L=$ `A.G L b x n` have positive orthogonal negatives and lie under
$H$, and such that
$v(b,x,n)=\mathrm{twistedWeight}(a,\mathrm{modified}(H,\alpha,\mathrm{parameters}(\chi,c,b)))$.
`signedLevi`, applied to these heights, to the roots, characters and
coefficients of $A$ and to the permitted selections `A.allowed`, expands
this value as $\sum_L c_L(b)\,\mathrm{twistedWeight}(L,G_L)$; the basis sum
in `SignedLeviStatement` is `A.coefficient L` by definition. Multiplying by
$\mathrm{pull}_b$ gives the identity.

*Integrability.* Eventually each $w_L$ is integrable at $b$. By
`integrableAt_iff` and `Successive.const_mul` every summand on the left is
successively integrable, by `Successive.sum` so is the sum, and by
`Successive.congr` and the pointwise identity so is
$\mathrm{pull}_b\,v$. This is `C.IntegrableAt v b`.

*Generic equality.* By `orbital_apply`, `C.orbital v b` is
`R.factor b` times the iterated integral of $\mathrm{pull}_b\,v$.
`triple_congr` replaces the integrand by the left side of the pointwise
identity. `triple_sum` splits the integral into the sum over $L$, and
`triple_const_mul` with `orbital_apply` identifies the $L$-th term with
$c_L(b)\,$`C.orbital (A.weight L) b`. The sum is `A.deformation b`. This
holds for all $b$ near one in general position, which is
`GenericEq S (C.orbital v) A.deformation`.

## The limit

`LogChart.raise L h`, for a chart $L$ of degree bound $D$ and $D\le D'$, is
the same chart under the degree bound $D'$. All its fields are those of
$L$, and only the degree bound is weakened by $h$. Hence
`compactTerms_mono` shows that `compactTerms F I D` is contained in
`compactTerms F I D'`. A compact term keeps all its witnesses, with the
chart replaced by its raise. Its nonvanishing condition, norms and
integrals are literally those of $L$.

In `assemblyLimit`, let $S$ separate constants, and let $f$ be generically
equal to some $h$ in the complex span of `correctedTerms F I S`.

1. The filter $\mathcal N[\mathrm{positions}\,F\,S]\,1$ is nontrivial.
   Otherwise the constant $1$ would be generically equal to
   $0\in$ `positiveSpan F S`, against the separation of constants.
2. By induction on the span, every element of it agrees eventually on
   $\mathcal N[\mathrm{positions}\,F\,S]\,1$ with an element of the span of
   `compactTerms F I D`, for some $D$.
   * A generator is `C.orbital v` with data as in `correctedTerms`.
     `extremalLimit` gives the eventual integrability of the intermediate
     weights and `CompactValue S A.deformation z` for the limit $z$. This
     provides $D$ and $g$ in the span of `compactTerms F I D`, generically
     equal to `A.deformation`. With the integrability, `correctedComparison`
     gives `GenericEq S (C.orbital v) A.deformation`, and the two generic
     equalities compose.
   * For zero take $D=0$ and $g=0$.
   * For a sum take the maximum of the two degree bounds, use
     `compactTerms_mono` with `Submodule.span_mono` on each summand, and add.
   * A scalar multiple keeps the degree bound.
3. Composing with the generic equality of $f$ and $h$ gives
   `CompactValue S f (g 1)` for the resulting $D$ and $g$. `compactValue_of`
   then gives the convergence of $f$ to $g(1)$ along
   $\mathcal N[\mathrm{positions}\,F\,S]\,1$. As the filter is nontrivial,
   `limUnder` of $f$ is $g(1)$. This gives both assertions.

The polynomial degree bound is not uniform over the generators. Only the
bound in `LogChart.degree` changes in step 2, so all integrals in the
compact terms are preserved. The value of $f$ at the identity plays no
role.

`orbitAssembly` collects the two clauses.
