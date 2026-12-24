# The finite and adelic conditions on a global rigid class

Fix a number field, a system of lifts of its places, and an exhaustive
tower $S$ of indices. In T. Kaletha, *Global rigid inner forms* (2018),
§3.5, Proposition 3.5.2 prescribes two images of the canonical class.
`BandH2.IsCanonical S` imposes both conditions on a class $\xi$ in
continuous $H^2(\Gamma,P(\bar F))$.

* `BandH2.FiniteCondition` requires the projection of $\xi$ to be
  distinguished at every admissible index, using `TateCanonical`.
* `BandH2.AdelicCondition S` requires equality of its adelic image with
  the class assembled from canonical local extensions, in degree two of
  the inverse limit complex of adelic tori as in `LocalCanonical`.

The intended towers are admissible. For any such tower, two classes
satisfying the finite condition have the same projection at **every**
index. Choose a stage dominating that index, use uniqueness of a
distinguished class at that stage, then project down. This does not
establish equality in continuous $H^2(\Gamma,P(\bar F))$, where a first
derived inverse limit can intervene.

Assume `FiniteTransitionStatement`. By the same cofinality argument,
being distinguished along the tower suffices for the finite condition.
If the infinite-place components are compatible with the global
fundamental class at each stage, `Tower.distinguishedSystem` forms
the inverse system of distinguished classes. Its successive equalities
follow from transition compatibility and finite uniqueness.
`Tower.finiteImages_eq_iff` identifies the finite condition with lifting
this system. Applying `Tower.FiniteClasses.lift` gives such a lift.
The infinite-place hypothesis follows from
`RealFundamentalClassStatement`, or directly when every infinite place
of the base field is complex. Both existence results here still assume
finite transition compatibility. Whether a lift satisfies the adelic
condition is a separate question.
