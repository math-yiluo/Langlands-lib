# Extracting the product of local forms from the restricted comparison

`Langlands.Endoscopy.Real.RestrictedTrace.productExtraction` proves
[`ProductExtractionStatement`](RestrictedTrace.md). It recovers the
pure-test product equality for **one** globalization at the end of
AGIKMS p. 198, with the omitted places fixed at their units. The result
keeps all retained finite factors. Their cancellation on p. 199 is a
separate step.

## The separating test

For a real tuple $b=(x,y)$ write $n(b)$ and $g(b)$ for `RealTuple.twisted`
and `RealTuple.stable`. Each multiplies the distinguished value at $x$
by the product of the auxiliary values at $y_a$. For a tuple $z$ of
retained finite tests, let $N$ and $B$ be the corresponding products of
twisted and stable values over $S$. All these evaluations use the common
test spaces of [`LocalFormFamily`](LocalFormProduct.md), so the stable
values already account for local transfer.

`Comparison.separator` gives a place $v\in V$ satisfying `Excludes` for
the chosen lift. Applying `Separation` there gives one real tuple $b_0$
with $n(b_0)\ne 0$ such that the twisted tensor for $(b_0,z)$ isolates
for **every** $z$. Now fix arbitrary $b,z$. Only the tensor for $(b_0,z)$
needs to kill every competing simple transfer.

Apply `Comparison.pullback` to this tensor. In `ComparisonData.twisted`,
replace the global Whittaker operator by `tensorOp` using
`Normalized.operator`. On the stable side `Factorization.transfer`
identifies the Artin transfer with the specified stable tensor. Expand
both evaluations by `Factorization.twisted` and `Factorization.stable`.
Both volume ratios equal one by `Normalized.measures`. At each omitted
place the fixed unit has value one on each side by `unitTwisted` and
`unitStable`. Thus `finprod_eq_one_of_forall_eq_one` reduces each away
product to one. The resulting equality `hsep` is

$$
n(b_0)N=g(b_0)B.
$$

## Varying the real tests

Apply `CrossRelation` to $y_a$ and $(y_0)_a$ at every auxiliary place,
where $b_0=(x_0,y_0)$. `Finset.prod_congr` multiplies the equalities
and `Finset.prod_mul_distrib` separates the two products on each side.
Combine them with the distinguished relation at $x,x_0$, rearranging
factors by `mul_mul_mul_comm`. This gives `hcross`, namely
$n(b)g(b_0)=n(b_0)g(b)$. Hence

$$
 n(b_0)\bigl(n(b)N\bigr)
 = n(b)\bigl(n(b_0)N\bigr)
 = n(b)\bigl(g(b_0)B\bigr)
 = n(b_0)\bigl(g(b)B\bigr).
$$

`mul_left_cancel₀` cancels $n(b_0)$ using exactly the witness from
`Separation`. This proves `LocalFormFamily.ProductIdentity` for arbitrary
$x,y,z$. The argument allows $g(b_0)=0$ and vanishing values at the
variable tests. It requires neither nonvanishing nor local comparison
at any retained finite place. Empty auxiliary or retained products
also work.

## Application to real groups

* Supply the globalization, actual test spaces, twisted trace and stable
  product character, and prove `Comparison` independently of the desired
  real identity. The route through `RestrictedComparisonStatement`
  requires family membership, the archimedean tests, the stable model,
  the stabilized and spectral expansions and the smaller-degree results.
  The extraction uses only the separator and restricted pullback from
  that comparison.
* Verify the pure tensors and their transfer, the two factorizations,
  compatible Haar measures and Whittaker normalizations, and both unit
  evaluations. `Normalized.covers` requires all omitted places to be
  unramified, even though the calculation uses the unit values directly.
  Prove separation on the available spaces, including twisted
  nonvanishing and isolation uniformly in the retained finite tests.
* Establish the real cross relations there. Proportionality by a fixed
  scalar at each real place, as in AGIKMS p. 197, suffices by substitution.
  This step does not determine those scalars. To apply
  [`consecutiveLocalFormProducts`](ConsecutiveLocalFormProductsProof.md)
  one needs the two globalizations of degrees $d,d+1$ with $d>1$, the
  compatible real identifications and common auxiliary parameter of
  (♭) on p. 198, and `LocalIdentities` for each family with the same two
  multipliers. These include the retained finite comparisons and nonzero
  stable values on available tests at every retained and real place.
  All inputs must avoid assuming the scalar conclusion of Lemma E.3.1
  or results that rely on it, as explained in Remark E.3.2.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Appendix E.2–E.3, pp. 197–199,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
