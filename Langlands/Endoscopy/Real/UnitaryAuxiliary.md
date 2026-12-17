# Cancellation from one comparison with independently normalized tests

This is a derived variant of the product argument of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Lemma E.3.1, pp. 197–199.
It applies when the auxiliary normalizations can be checked separately.
For instance, the two even degrees in `CMQuadraticParity` leave a simultaneous
minus sign possible. Here one can use a single field of any degree, including
even degree. The indices and the local forms can vary freely within that field.

## Which tests suffice

For `L : LocalFormPair` write $T,S$ for the twisted form and the stable
form pulled back to the same available tests. `L.HasMatchingTest` means
that some $x$ satisfies $T(x)=S(x)\ne0$. There are several ways to supply it.

* `matchingTest_of_eq` uses equality of the forms and a stable witness.
  `matchingTest_of_retained` specializes this argument to a retained finite
  place. Use the two unit evaluations on a `UnitLine` when available.
  Otherwise supply local equality and a nonzero twisted evaluation there.
  No assertion about transfer being onto is needed.
* `matchingTest_of_sum` takes two evaluations of the same finite linear
  combination with a common nonzero result. Linearity provides the test.
* `matchingTest_of_limit` allows convergence of the two values on the same
  family of tests along a nontrivial filter to the same nonzero $q$. The
  joint range of $(T,S)$ is a closed linear subspace of $\mathbb C^2$, so it
  contains $(q,q)$. There is no topology required on the test space.

If $T(x)S(y)=T(y)S(x)$ for all tests, substituting a matching test for $y$
and cancelling $S(y)$ proves equality of forms (`HasMatchingTest.agree`).
Any proportionality $T=cS$ implies this cross relation (`cross_of_smul`).

## From the restricted comparison to scalar one

`LocalFormFamily.cancelMatching` starts with `ProductIdentity` from
[LocalFormProduct](LocalFormProduct.md). Choose one matching test per
auxiliary real place and per retained finite place. For every distinguished
$x$, substitution gives $T_0(x)AB=S_0(x)AB$, with $A,B$ the stable products
on the chosen auxiliary and finite tests. Both are nonzero, including for
empty products. Cancellation proves $T_0=S_0$ without any proportionality
or nonvanishing assumption on the distinguished pair.

`RestrictedTrace.PureTests.singleComparison` takes the
[product extraction implication](RestrictedTrace.md), a restricted comparison,
normalized pure tests, factorization and separation. It assumes $T_0=cS_0$,
the auxiliary cross relations, and the matching tests above. Extraction gives
`ProductIdentity`, so cancellation and the auxiliary cross relations give
`RealFormsAgree`. The separator and separation give a tuple with nonzero
real twisted product. Its distinguished component detects $T_0$ and hence
$S_0$. Evaluation there gives $c=1$.

The matching tests at auxiliary places require independent local information.
The argument supplies neither their normalization nor the global comparison,
the extraction implication or its analytic and arithmetic inputs. In
particular a bound on a finite local degree alone supplies no matching test.
