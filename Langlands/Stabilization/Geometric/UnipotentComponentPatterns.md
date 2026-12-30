# Regular orbital patterns on one component

The stable sum of Arthur, *A stable trace formula I*, §1, p. 21, and
the regular transfer sum of §4, p. 64, involve rational class indices.
When comparing these sums on a multiple group one must keep track of
the component used for the auxiliary test. This module identifies the
corresponding subset of the joint infinite patterns.

`OnComponent` selects a local factor by the component of any of its
points. The orbit formula shows that this is independent of the point.
`SameComponent` describes a transversal in one component of a regular
geometric fibre. `SameComponent.index` indexes the factors on that
component by the transversal. Existence of geometric representatives
in each factor gives surjectivity. Freeness of the central action in
`same_factor_iff` converts equality of factors to rational conjugacy,
giving injectivity.

Take a point of a global ordinary class in the given regular stable
class. `Selected` keeps the infinite patterns in its components.
`componentEquiv` identifies them with the product of the local factor
sets in those components. For surjectivity, fill the finite coordinates
with the factors of the original ordinary class. Any point of the
resulting tuple has the required component indices at infinity. The
finite indices are unique, so the tuple is compatible with the original
point and hence admissible. `transversalEquiv` then applies any supplied
local equivalences and assembles a tuple in the product of finite
transversals.

The result requires all infinite places in the original set and the
chosen global point. It leaves contributions outside the selected
components to be accounted for in the orbital sum.
