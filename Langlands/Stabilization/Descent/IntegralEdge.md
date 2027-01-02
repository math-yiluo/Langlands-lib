# The integral edge of the descent character diagram

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.6.5, pp. 846–847, the third condition on a parameter
tests the integral subgroup at each finite place outside \(V\).
`Edges.integral_iff` derives this condition from compatibility of the
two evaluations on elementary norm tensors.

`Setting.WeilModel.atInertia` restricts the local Weil isomorphism
of the arithmetic model to an isomorphism of inertia groups. To check
this restriction, the proof compares the topology and valuative
relation of the canonical \(p\)-adic structure with those of the
completion. Their absolute inertia groups agree. The local isomorphism
commutes with projection to the absolute Galois group, so the inverse
images of these inertia groups correspond as well.

At \(v\notin V\), take the auxiliary quotient presentation \(Z\) with
inertia fixing its centre \(Z_0\). Take a Galois extension \(L/F\)
unramified at \(w\mid v\) and a free integral lattice \(D\) for the
local Galois group \(G\). The calculation uses a surjection
\[
 q:(\mathcal O_{L_w}^{\times}\otimes D)^G\to T_v
\]
and an injection \(j:Z_0\to\operatorname{Hom}(D,\mathbb C^\times)\).
Here \(T_v\) represents the integral abelianization. The required
compatibility is that on every lifted cycle the global character,
evaluated via \(q_3\) at the single coordinate
\(q(N(\operatorname{rec}(i)\otimes m))\), equals the value at \(m\) of
the central inertia homomorphism in coordinates \(j\). The reciprocity
map uses the geometric convention of `IntegralReciprocity`.

Every parameter has a lifted representative. Apply `UnitNorm.detects`
to its character on the single coordinate, transport the resulting
vanishing condition along `atInertia`, and use `Edges.ramification_iff`.
The result identifies membership in the covering range with triviality
on the entire \(v\)-coordinate. This proves the implication from the
specified evaluation formula. Construction of the global character
pairing and verification of the formula for that pairing are separate.
