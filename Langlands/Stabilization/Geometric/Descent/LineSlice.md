# A common normalization for ordinary Jordan slices

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–16, uses bases associated to semisimple classes and component
orbits on unipotent distributions. This module derives a criterion for
several slices to define such a basis together, allowing changes of
scale at singular orbital labels. The coefficient conventions are
those of *A stable trace formula I. General expansions*, §1, (1.4)
and (1.6), §2, (2.4)–(2.6), and §§5 and 7.

For a fixed ambient distribution basis \(A\), each `LineSlice` has
its own local descendant, test space, unipotent basis and ordinary
germ transport. It specifies a part and the semisimple class of the
slice, and requires conjugation compatibility of the unipotent
coordinates. A family \(W\) is `Compatible` when

* slices of the same part and class have the same set of transported
  forms, and
* in each represented block one slice satisfies `OrbitalLines`. Its
  forms span that block and contain a nonzero multiple of each orbital
  form, with the regular normalizations fixed.

`compatible_iff` characterizes this condition by existence of a unique
function \(s\) on the invariant basis labels with values in
\(\mathbb C^\times\) satisfying `Realizes`. This function is one on
all regular orbital labels and away from orbital labels covered by \(W\).
There must exist a common choice of blocks for the rescaled basis
that realizes the ordinary Jordan basis of every slice in \(W\).
The choice of blocks need not be unique.

For each covered orbital label choose the multiple on one slice.
Equality of transported sets makes this choice work on every slice
of the block. Independence on component orbits gives uniqueness.
Choose the transported basis of one slice for each represented block
and keep the rescaled original basis elsewhere. The range criterion
for an assembled basis proves realization, and in reverse it recovers
both conditions on \(W\). The construction also applies to the empty
family.

For any such diagonal change and block assembly, `coefficients`
applies the two basis changes successively to a coefficient family
with `EllipticInputs`. The assembled family still satisfies those
inputs. Its invariant elliptic coefficient on an orbital label \(i\)
is \(s(i)^{-1}a_{\rm ell}(i)\). Raw projection on that label and
the central and noncentral comparison propositions are each equivalent
before and after the change. These equivalences transport the hypotheses
and conclusions of comparison arguments without supplying the comparisons
themselves.
