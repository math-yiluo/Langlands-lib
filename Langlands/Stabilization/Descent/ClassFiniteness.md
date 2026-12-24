# Finiteness of stable classes in the two branches of VI.5.9

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.9 (p. 704), reduce the finiteness assertion (1) to two
questions about classes. `ClassFinitenessStatement` gives the following
versions over a number field \(F\) at the fixed finite set \(V\).

* Given good levels and a family of separating adelic invariants, only
  finitely many semisimple stable classes meeting a compact set at \(V\)
  contain the projection of a rational point conjugate into the chosen
  hyperspecial cosets at all places outside \(V\).
* For a given family of norm charts satisfying Weyl compatibility, only
  finitely many stable classes on the original space correspond to one
  specified stable class on the endoscopic space. This assertion needs
  neither the adelic invariants nor the conditions on levels.

## The compactness condition

In VI.2.1 (pp. 622–623) the compact set, up to split central translation,
meets a **rational** conjugacy class locally. The application in VI.5.9
concerns a **stable** class meeting a compact set. Here `Input.Crosses`
allows any member of that stable class. The point in the compact set
can differ from the projection of the rational point.

`Input.Invariants` specifies an additional geometric input for treating
this distinction. It gives a continuous map to \(\mathbb A_F^n\) on
the product of the groups at \(V\) and the level subgroups outside \(V\).
The coordinate \(k_v\) in an outside level stands for \(k_v\xi_v\)
in the twisted space. The value must belong to the diagonal \(F^n\)
whenever the coordinates at \(V\) are stably conjugate to the projection
of one rational point and the outside coordinates represent local
conjugates of that point. Equal values must imply geometric conjugacy
at every place of \(V\), expressed by `SameOrbit` on geometric points.
These are the properties expected from invariant functions separating
semisimple geometric orbits. Existence of such a family is a hypothesis
of the first assertion.

The second assertion uses `endoscopicClasses` from `StableCorrespondence`
in the direction from endoscopic to original classes. It allows several
stable classes in one geometric orbit.
