# Lifting Picard families to the neutral subgroup

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 4.10.2,
pp. 71–72, uses the quotient of \(J_a\) by \(J_a^0\), supported at
finitely many points with finite stalks. Write \(i:J\to K\) for this
inclusion, so \(J\) is the neutral subgroup. The lifting statement here
is a family version of the geometric argument. It is phrased for smooth
affine commutative \(K\) with connected fibres on a nonempty open.

## Geometric assertion

`NeutralReductionStatement` is a proposition, left unproved in this
module. It quantifies over an algebraically closed field \(k\) and an
irreducible topologically noetherian scheme \(X\) locally of finite type
over \(k\), of dimension at most one. Given `NeutralInclusion i`, any
parameter scheme \(S/k\) and any \(K\)-torsor \(Q\) on \(S\times_k X\),
it asks for `ReductionCovers` with the following properties.

* There is a finite nonempty list of finite étale surjections
  \(D_d\to S\). Each \(D_d\) is connected if \(S\) is connected.
* Over each \(D_d\times_k X\) there is a \(J\)-torsor \(P_d\) and
  an equivariant map along \(i\) into the pullback of \(Q\).
* For any \(s\in S(k)\) and any reduction \(R\to Q_s\), the \(J\)-torsor
  \(R\) is isomorphic to a fibre of some \(P_d\) at a lift of \(s\).
  The isomorphism need only identify the underlying \(J\)-torsors.

The finite étale covers are motivated by the choices of a component
of the restricted torsor at each exceptional point. Over a connected
parameter one would take the connected components of the finite étale
scheme of these choices. This formulation asks for enough reductions to
compute components. It does not assert a universal property for the covers
or identify the kernel group scheme.

## Consequences proved from this assertion

`reductionClasses X i U` consists of the classes in \(\pi_0(\mathrm{Bun}_J)\)
of torsors admitting an equivariant map along \(i\) to \(U\).
It is invariant under isomorphism of \(U\). `ReductionCovers.mem` uses
compatibility of restriction with composition to put the class of each
lifted fibre in this set. Each rational parameter has a rational lift to
every cover by taking a rational point of the nonempty finite type fibre
over the algebraically closed field.

If \(S\) is connected, `classes_eq_range` computes the set for **every**
rational parameter using just one rational point of each \(D_d\).
Connectedness makes the class of \(P_d\) independent of that choice.
Exhaustion gives the reverse inclusion. Passing along the generators of
the equivalence by connected families proves `NeutralInclusion.classes_eq`.
Taking \(S=\operatorname{Spec} k\) and using `picardPointEquivalence`
gives finiteness and nonemptiness for every \(U\).

`NeutralInclusion.fiber_eq` identifies the fibre over the class of
\(U\) with this set. Indeed, extend a representative of any class in
the fibre to a \(K\)-torsor \(V\). The classes of reductions of \(V\)
and \(U\) agree by the preceding result. The converse follows from
the formula for the component map. This proves `surjective_finite_kernel`
by taking arbitrary \(U\) for surjectivity and the trivial torsor for the
kernel. Finally `anisotropic_iff` applies the finite-kernel criterion
for a surjective homomorphism. All these conclusions about the neutral
inclusion retain `NeutralReductionStatement` as a hypothesis.
