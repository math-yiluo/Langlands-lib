# An integral maximal torus through the endoscopic torsion point

`Langlands.Endoscopy.Weighted.diagramEpsilonTorus` proves
[`DiagramEpsilonTorusStatement`](DiagramEpsilonTorus.md).
Write \(K=F^{\rm sep}\), \(F^{\rm nr}\) for the inertia fixed field, and
\(\epsilon\in H(K)\) for the given point. It lies in the unramified integral
subgroup \(M(\mathcal O_{F^{\rm nr}})\), satisfies \(\epsilon^n=1\) for some
\(n>0\) prime to the residue characteristic, and every
\(\sigma(\epsilon)\epsilon^{-1}\) is central. The proof constructs an automorphism
\(\alpha\) of \(H\) from conjugation by \(\epsilon\), the neutral fixed group
\(i:D\to H\) of \(\alpha\) with an intersected model \(N\), and a maximally split
maximal torus \(t:T\to D\) with an intersected model \(Q\). It then shows that
\(t\) is maximal in \(H\) by passing through the centralizer of \(t\) in \(H\).
That centralizer contains \(\epsilon\).

The helper lemmas sit in the namespace
`Langlands.Endoscopy.Weighted.DiagramEpsilonTorus` and are private. The
descent of the corrected conjugation (`descend_inner`, with `ext_points`,
`ext_geometric` and `conj_eq_of_central`) and the integral extension of a
homomorphism (`extend_hom`) are adapted from the private lemmas of the same
names in [`UnramifiedTwistComparisonProof`](UnramifiedTwistComparisonProof.md).
`split_unramified` is the lemma of that name in
[`DiagramIntegralChamberProof`](DiagramIntegralChamberProof.md).
`reductiveModelTorus_closed` repeats the proof of
[`reductiveModelTorus`](../../Geometry/Building/ReductiveModelTorusProof.md).

## The automorphism and its integral extension

**Descent.** `descend_inner` applies to \(\epsilon\) with the central
discrepancy hypothesis. Over \(K\), conjugation by \(\epsilon\) is the inner
automorphism of the base change of \(H\) at the point corresponding to
\(\epsilon\). For each \(\sigma\in\operatorname{Gal}(K/F)\),
`descentBasePoint_innerIso` identifies the \(\sigma\)-conjugate of this inner
automorphism with conjugation by \(\sigma(\epsilon)\). Two points that differ
by a central element give the same conjugation on \(K\)-points
(`conj_eq_of_central`, with `inv_mul_mem_center` to move the central factor
to the other side). By `ext_points`, two endomorphisms of a connected
reductive group over an algebraically closed field that agree on rational
points are equal. Hence the inner automorphism is Galois compatible, and
`Descent.GaloisHom.iso` descends it to an automorphism \(c\) of \(H\). On
\(K\)-points \(c\) acts by \(x\mapsto\epsilon x\epsilon^{-1}\), and its base
change to \(K\) is the inner automorphism. Set \(\alpha=c\) as an element of
`Aut H`.

**Finite order.** By induction, \(\alpha^m\) acts on \(K\)-points by conjugation
by \(\epsilon^m\). Hence \(\alpha^n\) acts trivially on \(K\)-points. Base
change along \(F\to K\) is faithful because the field extension is fpqc, so
`ext_geometric` gives \(\alpha^n=1\). The torsion condition for \(\alpha\) uses
the same \(n\).

**Integral extension.** Since \(\epsilon\in M(\mathcal O_{F^{\rm nr}})\), a point
\(x\) of \(H(K)\) lies in this subgroup if and only if
\(\epsilon x\epsilon^{-1}\) does. `extend_hom` turns this into integral
homomorphisms \(\varphi:M\to M\) over \(c\) and \(\psi:M\to M\) over \(c^{-1}\).
It applies `IntegralModel.unramifiedSmoothHomExtension`, which needs a
smooth source model and preservation of the unramified integral points, and
identifies these points through the inertia fixed field.
`IntegralModel.Iso.ofHoms` assembles \(\varphi\) and \(\psi\) into an
isomorphism of models, so \(\varphi\) is an isomorphism.

## The neutral fixed group and its model

`exists_smooth_fixed` gives a smooth closed fixed subgroup \(j:H'\to H\) of
\(\alpha\). Its identity component \(D\) with \(i=j\circ\iota\) is a
connected fixed subgroup. It is a closed subgroup, since the identity
component inclusion and \(j\) are closed.
`FixedTorusCentralizer.isConnectedReductive_of_isConnectedFixed` shows that
\(D\) is connected reductive, because \(\alpha\) has finite order.
`FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed` gives
\(\alpha\circ i=i\).

`exists_reductive_neutralFixedModel` is applied with
[`finiteFixedReductive`](../../Geometry/Building/TameDescent/FiniteFixedReductiveProof.md),
the model \(M\), the integral extension \(\varphi\), and the order \(n\), which
is a unit in \(\mathcal O_F\) because it is prime to the residue
characteristic. It supplies a reductive model \(N\) of \(D\) with a closed
integral homomorphism \(e:N\to M\) extending \(i\) and the description of
\(N(\mathcal O_F)\) by inverse image. `unramifiedUnit_eq_comap` supplies the
same description of the unramified integral points. Together they make \(N\)
an intersected model for \(i\) in \(M\).

## A maximally split torus with a closed integral model

`reductiveModelTorus_closed` follows the proof of `reductiveModelTorus`. The
reductive model \(N\) over the henselian ring \(\mathcal O_F\) with finite
residue field is quasi-split. A maximally split maximal torus of a Borel
subgroup of the special fibre lifts to a relative torus of the integral
Borel subgroup. This torus is fibrewise maximal in \(N\): it is maximal at the
closed point, the maximal-torus locus is open, and every point specializes
to the closed point. Its generic fibre \(t:T\to D\) is maximally split
because it lies in a Borel subgroup. The lemma also records what the
statement of `reductiveModelTorus` omits. The integral homomorphism
\(e_t:Q\to N\) extending \(t\) is the composite of two closed immersions, the
inclusion of the lifted torus into the integral Borel subgroup and the
integral Borel subgroup into \(N\) (`relativeParabolicClosed`). Hence \(e_t\)
is closed.

With \(e_t\) closed, `IntegralModel.Hom.integralPoints_eq_comap` and
`unramifiedUnit_eq_comap` make \(Q\) an intersected model for \(t\) in \(N\).
The composite \(e\circ e_t\) is closed and extends \(i\circ t\). The same two
lemmas make \(Q\) an intersected model for \(i\circ t\) in \(M\).

## Maximality in the ambient group

`fixedTorusCentralizer` applied to \(\alpha\), \(i\) and the maximal torus \(t\)
of \(D\) gives a maximal torus \(c_C:C\to H\) representing the centralizer of
\(i\circ t\) in \(H\).

**\(\epsilon\) centralizes the torus.** Let \(g\in H(K)\) be the point
corresponding to \(\epsilon\). By `mem_torusCentralizer_base_iff`, \(g\)
centralizes the base change of \(i\circ t\) exactly when composing it with the
inner automorphism of \(g\) changes nothing. That inner automorphism is the
base change of \(\alpha\), and \(\alpha\circ i=i\), so \(g\) lies in the
centralizer. By `torusCentralizer_baseChange` and
`SubgroupFunctor.IsRepresentedBy.baseChange`, the base change of \(c_C\)
represents the centralizer over \(K\). Hence \(g\) is the image of a point
\(y_0\in C(K)\).

**The centralizer is fixed by \(\alpha\).** Over \(K\),
`IntegralModel.innerIso_hom_comp_rational` rewrites the base change of
\(c_C\) followed by conjugation by \(g=c_C(y_0)\) as conjugation by \(y_0\) on
\(C\) followed by \(c_C\). Since \(C\) is commutative,
`FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm` makes that
conjugation trivial. Thus \(\alpha\circ c_C\) and \(c_C\) have the same base
change, and faithfulness of fpqc base change gives \(\alpha\circ c_C=c_C\).

**The torus is its own centralizer.** \(C\) is connected, being a torus. By
`FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed`, \(c_C\) factors
as \(i\circ c'\) for some \(c':C\to D\), and `IsClosedSubgroup.of_comp`
shows that \(c'\) is closed. The torus \(i\circ t\) lies in its own
centralizer (`range_le_torusCentralizer`), so it factors as \(c_C\circ s\)
through the representative. Cancelling the closed immersion \(i\)
(`cancel_closed`) gives \(c'\circ s=t\). Since \(t\) is maximal in \(D\) and \(C\)
is a torus in \(D\) through \(c'\) containing \(t\), the map \(s\) is an
isomorphism. `IsMaximalTorus.iso_comp` transports the maximality of \(c_C\) to
\(i\circ t=c_C\circ s\).

## The point of the torus and the conclusion

Let \(b\in T(K)\) be the image of \(y_0\) under \(s^{-1}\). Then
\((i\circ t)(b)=c_C(y_0)=\epsilon\). The unramified integral points of \(Q\) are
the inverse image of those of \(M\) under \(i\circ t\), so
\(b\in Q(\mathcal O_{F^{\rm nr}})\) because \(\epsilon\in M(\mathcal O_{F^{\rm nr}})\).
The maximal torus \(i\circ t\) is a monomorphism, so it is injective on
\(K\)-points. Hence \((i\circ t)(b^n)=\epsilon^n=1\) gives \(b^n=1\). Finally,
`split_unramified` shows that \(T\) splits over \(F^{\rm nr}\). A commutative
reductive model is a relative torus, and the generic split-torus map of its
unramified base change is an isomorphism.
