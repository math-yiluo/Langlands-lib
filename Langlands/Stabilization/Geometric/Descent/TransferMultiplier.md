# Multipliers in stable orbital descent

This is the regular-to-singular argument used for James Arthur,
*A stable trace formula II. Global descent formulas*, §4, Lemma 4.2,
(4.6)–(4.7), pp. 55–56. It works simultaneously at the places in the
finite set. The dependence of the quotient of regular transfer factors on
the abelianization at infinity motivates `SliceMultiplier`.

A multiplier is a function on the points of the descendant, constant on
stable classes modulo the torus, taking the fixed value $c$ on the local
derived groups of the designated component. `Acts f g` means that $g$ is
the pointwise product of the multiplier with $f$ on the height domain.
This formulation requires a product in the test space only for the
particular test being used.

* `Acts.regular` evaluates each orbital integral in a normalized stable
  sum. The conjugates used in the quotient integral belong to the
  corresponding orbit and hence have the same multiplier as the sample.
  Pull out the scalar, sum over the ordinary classes, and cancel the
  common nonzero measure ratio.
* `Acts.restrict` takes the product back along the actual inclusions of
  derived groups. The multiplier there is $c$. A label in `DerivedBasis.labels`
  factors through this restriction, giving `Acts.label` even for
  distributions involving derivatives on the derived group.
* `Acts.transport` assumes that the regular stable orbital forms of an
  ambient test and a descendant test differ by the multiplier on the
  simultaneous regular germ of the Jordan slice. By the first step, the
  product test has exactly the required germ. Evaluate the transported
  distribution there by `GermTransport.transport_eval` and apply the second
  step. This gives the scalar $c$ for all derived stable unipotent labels.

The regular comparison, realization of the product test and the
Harish-Chandra germ hypotheses in `GermTransport` are inputs. The argument
does not require the multiplier to be locally constant in central directions.
