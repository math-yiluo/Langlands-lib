# Reading two rows of extended transfer factors

The goal is to compare entries of the two transfer rows in James Arthur,
*A stable trace formula II. Global descent formulas*, §4, Lemma 4.2,
(4.6), pp. 54–56, using the Jordan decomposition of §1. This module gives
the test selection step, derived from finite support of the rows and the
ordinary Jordan correspondence. It takes the ordinary germ comparison on
the full distribution space, including nonorbital vectors.

`row` and `form` use the extended basis change and its linear form. A
missing image gives zero in each. `Isolates.eval` evaluates the expansion
using the delta function on the finite support, including when the chosen
coordinate is absent. `exists_isolates` specializes `RawInvariant.separate`
to finite sets for admissible ambient labels under elliptic local variation.

Assume trivial local rational component group and a basis on the ordinary
slice. Then `adjoin` sends the unipotent ordinary labels of the distinguished
tuple of components to the ambient labels by `neutralLabels`. It is injective.
Matching ordinary germs identify the evaluation at each such pair by
`adjoin_eval`. For a test supported on the chosen component, unipotent
coordinates of any other component vanish by `OnComponent.zero`. Indeed,
the finite collection of supporting orbits for each such coordinate lies in
the component of its semisimple part.

`simultaneous` chooses **one** admissible ambient test by adjoining the
relevant unipotent support of the second row to the first row's support.
This recovers the desired ambient entry. Every descendant test on the
specified component with matching ordinary germ then recovers the desired
descendant entry. The second row must have unipotent support. Existence
of a matching test with this component support and comparison of the two
transferred evaluations are separate matters.
