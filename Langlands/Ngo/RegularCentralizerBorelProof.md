# Borel containment by specialization along a line

`Langlands.Ngo.regularCentralizerBorel` proves
[`RegularCentralizerBorelStatement`](RegularCentralizerBorel.md), Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), Lemma 2.4.3, p. 34.

Let \(K\) be algebraically closed and let the affine group \(G\) over
\(K\) carry a split pinning \(p\) with `GoodCharacteristic K p.base`. Let
\(j\colon B\to G\) be a Borel subgroup and let \(X\) be a point of the Lie
algebra of \(G\) lying in the Lie algebra of the range of \(j\). Suppose
that \(i\colon H\to G\) represents `Lie.elementCentralizer G X` and that
\(\dim H\) equals the rank of the character lattice of the pinned torus.
The theorem shows that the centralizer functor of \(X\) is contained in the
range of \(j\) on every test scheme over \(K\), reduced or not.

The proof shows that every point of \(G\) fixing \(X\) lies in \(B\). It
puts \(X\) on a line inside \(\operatorname{Lie}B\) whose generic rational
stabilizers lie in \(B\), and specializes along the smooth orbit of the
Kostant section.

## From the centralizer to stabilizers of a constant point

The lemma `BorelSpecialization.centralizer_le` reduces the conclusion to
the following statement. For every test \(W\) over \(\operatorname{Spec}K\)
and every \(g\in G(W)\), if \(g\) fixes the constant point \(X_W\) under an
action \(b\) of \(G\) on the Lie algebra scheme realizing the adjoint
representation (`Lie.RepresentsAdjoint`), then \(g\) lies in the range of
\(j\) on \(W\).

`Lie.elementCentralizer_isClosedRepresentable` gives the centralizer a
closed representative. Since \(G\) is affine,
`SubgroupFunctor.le_of_closed_isRepresentedBy_of_affine_tests` reduces the
inclusion to tests \(\operatorname{Spec}A\to\operatorname{Spec}K\). Such a
test is isomorphic over \(\operatorname{Spec}K\) to the spectrum of \(A\)
with the induced \(K\)-algebra structure, and both subgroup functors are
stable under this isomorphism. On that spectrum,
`Lie.mem_elementCentralizer_adjoint_iff` turns membership of \(g\) in the
centralizer into the equation \(\operatorname{Ad}(g)X_A=X_A\). The
naturality `Lie.vectorPoints_naturality` and the formula of \(b\) on affine
points turn this into \(b(g,X_A)=X_A\).

## The regular point is a translate of the Kostant section

The pinning makes \(G\) smooth over \(K\). Take for \(b\) the adjoint action
`Lie.adjointAction G`, which realizes the adjoint representation by
`Lie.adjointAction_act_vectorPoints`. The Chevalley restriction theorem
`chevalleyRestriction` gives a restriction isomorphism \(e\). Then
\(\chi=\) `characteristicMapOf p e` is a characteristic map. The theorem
`kostantSection` supplies a Kostant section \(\varepsilon\) of \(\chi\).
By `regularOrbit`, the orbit map \((h,c)\mapsto b(h,\varepsilon(c))\) is
smooth and surjects onto the regular open `lieRegular p b`.

By `centralizer_dim_eq_fibre`, \(\dim H\) equals the dimension of the
stabilizer group scheme `fibreGroup` of \(b\) at the rational point \(X\).
The dimension hypothesis therefore says that this stabilizer has dimension
equal to the rank. In good characteristic, `lieRegularGeometric` turns this
into the statement that the point \(X\) lies in `lieRegular p b`. Since
\(K\) is algebraically closed, `SmoothSectionOrbit.exists_translate` gives
\(q\in G(K)\) with
\[
  b\bigl(q,\varepsilon(\chi(X))\bigr)=X .
\]
Regularity of \(X\) is used only here, to produce the transporter \(q\).

## A line in the Borel and specialization

The theorem `borelLine` gives \(v\) in the Lie algebra of the range of
\(j\) such that, for all but finitely many \(c\in K\), every
\(g\in G(K)\) with \(\operatorname{Ad}(g)(X+cv)=X+cv\) lies in \(B(K)\).
The exceptional set may contain \(0\).

Let \(T\) be the affine line `LieLine.lineBase K`, which is smooth over
\(K\) by `LieLine.smooth_lineBase`. The morphism `LieLine.family X v` from
\(T\) to the Lie algebra scheme takes the rational parameter \(c\) to
\(X+cv\) (`LieLine.parameter_family`). Apply
`ActionStabilizer.sectionOrbitSpecialization` to this family with the
closed subgroup \(j\) (`IsBorelSubgroup.isClosedSubgroup`). Its other
hypotheses are the following.

- \(\chi\) is invariant under \(b\) (`IsCharacteristicMap.adjoint_hom`).
- \(\varepsilon\) is a section of \(\chi\), the first part of
  `IsKostantSection`.
- The section orbit map is smooth (`SmoothSectionOrbit.smooth`).
- Every nonempty open \(U\) of \(T\) contains a rational parameter at which
  all rational stabilizing elements lie in \(B\). By `LieLine.dense`, \(U\)
  contains the rational point at some \(c\) outside the finite exceptional
  set. At that point the action equation \(b(g,X+cv)=X+cv\) becomes
  \(\operatorname{Ad}(g)(X+cv)=X+cv\), using the formula of \(b\) and
  injectivity of `Lie.vectorPoints`, so `borelLine` applies.

Now let \(f\colon W\to\operatorname{Spec}K\) be a test and let
\(g\in G(W)\) fix \(X_W\). Take the parameter \(t=c_0\circ f\), where
\(c_0\) is the rational point of \(T\) at \(0\). Then the family at \(t\)
is \(X_W\), because `LieLine.parameter_family` gives \(X+0\cdot v=X\) at
\(c_0\). Take the transporter \(q_W=q\circ f\). Naturality of the action
pulls the equation for \(q\) back to
\(b(q_W,\varepsilon(\chi(X_W)))=X_W\). Specialization then puts \(g\) in
the range of \(j\) on \(W\). This is the hypothesis of
`BorelSpecialization.centralizer_le`, which finishes the proof.

## Relation to Ngô's argument

Ngô first proves the lemma for regular semisimple \(x\): the centralizer is
a torus acting on the discrete fibre of the Grothendieck resolution.
Inside the pullback of the centralizer group scheme \(I\) to the regular
part of the Grothendieck resolution, he then considers the closed
subgroup scheme of elements in \(\operatorname{ad}(g)B\). This subgroup
agrees with the pullback over the dense regular semisimple open. Flatness
of the pullback of \(I\) then forces equality.

The Lean proof does not construct the Grothendieck resolution or use the
regular semisimple locus. A dense set of rational parameters on a line
inside \(\operatorname{Lie}B\), supplied by `borelLine`, takes the place of
the dense regular semisimple open. Smoothness of the Kostant section orbit
takes the place of flatness of \(I\). In the proof of
`sectionOrbitSpecialization`, this smoothness makes a parameter space of
pairs of transporters smooth, hence reduced. Containment of its underlying
image then gives a factorization through the closed subgroup, and this
factorization pulls back to arbitrary, possibly nonreduced, tests.
