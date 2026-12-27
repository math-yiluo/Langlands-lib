# Inertia at a pair of order one half

Let $F$ be a nonarchimedean local field of prime characteristic $p$ prime
to the ambient Weyl order. Fix a reflection-closed root set $M$ and an
integral toral point $Z$ over the separable closure. Suppose that exactly
one opposite pair in $M$ has positive order and all remaining roots in $M$
have order zero, as in `ToralPoint.OnePair F Z M i d`.

* `OnePair.wall` identifies the roots vanishing on the residue point
  of the subsystem as precisely $\pm\alpha_i$. In `OnePair.inertia_cases`,
  a Levi Weyl element acting on $Z$ by an inertia element therefore
  stabilizes this residue point. The subsystem Weyl order divides the
  ambient one. The stabilizer calculation in `ToralRootWall` shows that
  the element is the identity or the reflection in $\alpha_i$.
* For $d=1/2$, `OnePair.moved` shows that inertia moves the root value.
  A positive order in the inertia fixed field is at least one. If $Z$
  represents an integral regular parameter for an unramified quotient,
  `OnePair.exists_reflection` takes a correction for such an inertia element.
  The unramified action is trivial there, so the correction lies in the
  Levi Weyl group. It must act by the reflection on all character values.

For a torus over $F$ with its geometric character lattice identified by $e$
with the ambient lattice, `ToralChart.inertiaImage e` is the set of integral
linear maps obtained by transporting inertia through $e$. Assume the chart
condition for $M,Z$ and an action through an unramified quotient. Then
`ToralChart.inertiaImage_eq` says that for $d=1/2$ this set equals
$\{1,s_i\}$. Each chart action satisfies the same residue argument.
The identity occurs at the neutral element and the reflection at any
inertia element moving the root value.

These are local deductions from `SimpleRootPair`, `ToralRootWall` and
`TransverseRationality`. The half-order case occurs for the base orders
in Halleck-Dubé, Lemma 16.20, (16.4.1), pp. 158–159.
