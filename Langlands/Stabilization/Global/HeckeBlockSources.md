# Proper products and selected inducing terms

In Arthur, *The endoscopic classification of representations*, §3.4,
pp. 149–151, (3.4.8)–(3.4.10), a pair of labels outside the parameter
image excludes both proper Levi contributions and proper products.
See also Mok, *Endoscopic classification of representations of
quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 94–96,
(4.3.11)–(4.3.21), especially the proof of Proposition 4.3.4.
`HeckeBlockSourcesStatement` derives these two exclusions from
factorization and localization hypotheses. The class map \(q\) can
include a composite of standard embeddings.

## Product distributions

Fix a nonnegative radius \(t\) and a grouped component at a class \(c\).
`Products` requires a convergent sum formula on a spanning set of
symmetric tests. In each summand a linear map sends tests into the
algebraic tensor product of the symmetric test spaces of two lower
groups. The functional `pairing` evaluates the tensor of their stable
components. The index set, linear maps and generating set can depend
on \(c\). No finiteness of the index set is assumed.

For each summand `Pair` specifies complementary lower degrees, the
identity \(t^2=t_L^2+t_M^2\), compatibility of the lower imaginary
moments, the two twists and the standard polynomial product for \(c\).
The unramified conventions use the shifts preceding Arthur (1.4.1),
p. 27. By [finite-place transfer](HeckeBlockTransfer.md), the product
gives the finite part of `Reads` for every pair of transported lower
parameters. By [the radius calculation](HeckeBlockRadius.md), duality
in the ambient parameter system gives the required archimedean
equality. Closure of `HasSum` under addition and scalar multiplication
extends the test identity to the full span. These conclusions give
`HeckeParameter.Factors` in [HeckeSimpleForms](HeckeSimpleForms.md).

## Inducing selections

`Selections` concerns a joint display \(J\) and the regular classes of
the given proper Levi family \(H\). Whenever the selection at a pair
\(a\) and a regular class is nonempty, `Induction` requires the following
data at the actual radius of \(a\) and the image under \(q\) of its
finite class.

* A GL sum \(s\) of positive degree describes a polynomial family \(p\).
  Duality acts by inverse transpose up to conjugacy at exchanged places.
* Without a residual group, the degree is \(2\deg s\), the squared
  radius is \(2Q(s)\), and \(p\) times its exchanged reciprocal
  represents the class. Here \(Q\) is the second moment before
  projection away from the centre.
* With a residual group, a nonempty lower discrete selection supplies
  its label \(L\). Add \(L.n\) to the degree and \(t_L^2\) to the
  squared radius, and multiply by the twisted polynomial family of
  \(L\). The same lower compatibility as for a product is assumed.

The spectral norm specification gives nonnegativity of the radius of
\(a\). Pairing \(s\) with its dual cancels their first moments. The
finite and archimedean calculations therefore give `Reads`, including
for every possible transported residual parameter. This yields
`HeckeLevi.Inducing` in [HeckeSimpleSystems](HeckeSimpleSystems.md).

## The role of induction

Only the vanishing conclusions require `R.Below N` and separation of
ambient classes by standard coordinates. A nonzero evaluation on a
symmetric test would give a product source. A selected proper part in
the fibre would give a Levi source. [Lower-degree induction](HeckeInduction.md)
rules out each source outside the simultaneous image. In the second
case the conclusion is emptiness of every proper selection in the fibre.

The stable tensor expansion and the identification of the selected
inducing labels are trace formula inputs. The polynomial comparisons
and metric compatibility belong to the standard embeddings and
localization of parameters in the endoscopy and classification
programmes. Same-degree companions require a separate comparison.
