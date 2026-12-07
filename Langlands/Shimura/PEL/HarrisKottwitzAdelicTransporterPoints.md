# Adelic points of a conjugacy transporter

This module compares conjugacy by an adelic point with conjugacy over every
completion, for two rational sections of a group scheme over a number field
\(F\) whose centralizer is smooth and geometrically connected.

## Adelic points from local points

`Langlands.Global.nonempty_numberFieldAdelePoints_of_local` states: if \(X\)
is a smooth, separated, quasi-compact and geometrically connected scheme over
\(F\) with a point over every completion \(F_v\), then \(X\) has a point over
the adele ring \(\mathbb A_F\).

The proof spreads \(X\) out to a smooth, separated, quasi-compact and
geometrically connected model \(M\) over a ring \(\mathcal O_{F,S}\) of
\(S\)-integers (`exists_numberFieldSmoothConnectedModel`). The uniform
Lang–Weil estimate `Langlands.AlgebraicGeometry.uniformLangWeil` and
`numberFieldComponentAlmostAllIntegralPointLifts` give a finite set of finite
places outside which \(M\) has a point over the ring of integers of the
completion. Let \(T\) be the union of \(S\) with that set. The given local
points, transported to \(M\) by base change, are used at the infinite places and
at the finite places in \(T\); the integral points are used at the finite places
outside \(T\). `localProductPointMap_surjective` assembles these points into a
point of \(M\) over the product
\(\prod_{v \in T \cup \infty} F_v \times \prod_{v \notin T} \mathcal O_v\);
this uses that \(M\) is quasi-compact. Through the identification of this
product with the level-\(T\) subring of the adeles and the inclusion of that
subring into \(\mathbb A_F\), the point gives an adelic point of \(M\), and
`numberFieldSpreadAdelePointEquiv` turns it into an adelic point of \(X\).

## The transporter

Let \(G\) be a group scheme over a base \(S\), and let \(x, y\) be sections
of \(G\) over \(S\). The transporter from \(x\) to \(y\) is the pullback of
\(y\) along the orbit map \(g \mapsto g x g^{-1}\)
(`GroupScheme.conjugationOrbitMap`). Its points over a test scheme are the
conjugators taking \(x\) to \(y\) there.

- `isClosedImmersion_transporter_snd`: when \(G\) is separated, the section
  \(y\) is a closed immersion, so its base change, the projection from the
  transporter to \(G\), is a closed immersion.
- `isSeparated_transporter` and `quasiCompact_transporter`: the transporter is
  therefore separated over \(S\), and quasi-compact when \(G\) is.
- `transporter_property_of_cover`: suppose \(x\) and \(y\) are conjugate over
  a cover \(b\colon S' \to S\) and the centralizer of \(x\) is represented by
  \(T \to G\). Over \(S'\) the transporter is isomorphic to the base change of
  \(T\) (`transporterIso`, the torsor trivialization). So if the base change of
  \(T\) along \(b\) has a property \(P\) that descends along morphisms with a
  property \(Q\) satisfied by \(b\), then the transporter has \(P\) over \(S\).

## Local and adelic conjugacy

For a group scheme \(G\) over \(F\), the predicate `IsConjAdelic x y` on two
rational sections states that their images are conjugate in the group of
\(\mathbb A_F\)-points of \(G\), that is, as morphisms from
\(\operatorname{Spec}\mathbb A_F\) to \(G\) over \(F\).

`isConj_adeles_of_isConjAtEveryPlace` takes a separated quasi-compact group
scheme \(G\) over \(F\), rational sections \(x\) and \(y\) conjugate over an
algebraic closure \(\overline F\) and over every completion
(`IsConjAtEveryPlace`), and a smooth geometrically connected group scheme
representing the centralizer of \(x\). It concludes `IsConjAdelic x y`.

The proof applies `transporter_property_of_cover` to the cover
\(\operatorname{Spec}\overline F \to \operatorname{Spec} F\). Smoothness
descends along this surjective, flat and quasi-compact morphism, and geometric
connectedness descends along surjective morphisms
(`GeometricallyConnected.descendsAlong_surjective`). So the transporter is
smooth, separated, quasi-compact and geometrically connected over \(F\). A
local conjugator at a place \(v\) is an \(F_v\)-point of the transporter.
`nonempty_numberFieldAdelePoints_of_local` then gives an adelic point of the
transporter, and its projection to \(G\) conjugates \(x\) to \(y\).

`isConjAtEveryPlace_of_isConj_adeles` gives the converse with no hypothesis
on \(G\) or the centralizer: an adelic conjugator, composed with the
coordinate projection `adeleProjection` from \(\mathbb A_F\) to \(F_v\),
conjugates \(x\) to \(y\) over \(F_v\), since precomposition is a group
homomorphism on points. `isConj_adeles_iff_isConjAtEveryPlace` combines the
two directions.

## Source

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275
(1986), §9.6, printed p. 394, equation (9.6.2), counts the rational conjugacy
classes in the \(G(\mathbb A)\)-conjugacy class of a contributing semisimple
element \(\gamma\) as \(|\ker[\ker^1(F, I) \to \ker^1(F, G)]|\), where \(I\)
is the connected centralizer of \(\gamma\). There \(G\) is connected reductive
with simply connected derived group, so \(I\) equals the full centralizer. The
group \(\ker^1(F, I)\) consists of classes that are trivial at every place. So
the count uses that rational elements geometrically conjugate to \(\gamma\) are
\(G(\mathbb A)\)-conjugate to it exactly when they are conjugate in
\(G(F_v)\) for every \(v\). The equivalence
`isConj_adeles_iff_isConjAtEveryPlace` proves this step for any separated
quasi-compact group scheme over \(F\) whose centralizer at \(x\) is smooth and
geometrically connected. For connected reductive \(G\) over a number field,
the centralizer of a semisimple element is smooth, as is every group scheme of
finite type over a field of characteristic zero, and it is connected when the
derived group is simply connected. `LocallyConjugateClasses` in
`HarrisKottwitzCentralizerHasseKernel` expresses the local side.
