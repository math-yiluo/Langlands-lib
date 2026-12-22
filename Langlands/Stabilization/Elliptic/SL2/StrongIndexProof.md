# Strongly regular elliptic classes of SL₂: torus models and the trace equivalence

This module proves
[`StrongIndexStatement`](StrongIndex.md) as the theorem `strongIndex`:
for $\mathrm{SL}_2$ over every number field $F$, it proves all three
parts with no further hypothesis. The theorem `strongIndex_of_nonsplit`
derives `StrongIndexStatement` from the fact that the rational matrix of
every strong representative has nonsplit trace. `strongIndex` applies it
to `strongRepresentative_nonsplit`, which
[StrongIndexNonsplit](StrongIndexNonsplit.md) proves. The module uses
`realization : RealizationStatement`
([Realization](RealizationProof.md)), `normOne_kottwitzGroup :
DualStatement` ([Dual](DualProof.md)), the conjugacy theorem
`Endoscopy.EllipticSL2.conjugacy`, and the tools of
[StrongIndexConjugation](StrongIndexConjugation.md), among them
`choice_parts`, which proves the second part.

## The representative of a regular torus point

Fix a nonsquare $d$ and a torus model `m : TorusModel d`, which
`realization` supplies. For a regular point $z$ of the norm-one torus
of $F(\sqrt d)$, the section `m.point z` lies in its own centralizer,
which `m.centralizer` represents by the torus inclusion. So it lifts to
a rational point `m.torusPoint z` of the torus, and `m.rep z` is the
strong representative with choice `m.choice`; it is elliptic by
`normOne_kottwitzGroup`. Its rational matrix is `embed d z`
(`rationalCoordinates_point`), so its stable class is `geometric z`
(`TorusModel.rep_stable`).

## Conjugate representatives

Let `r` be a strong representative with stable class `geometric z`.
Then the images in $\mathrm{SL}_2(\bar F)$ of `embed d z` and of the
rational matrix of `r` are conjugate. By `conjugacy`, the two rational
matrices have the same trace and are conjugate by some
$g\in\mathrm{GL}_2(F)$, so `r.element` is `m.point z` followed by
`conjMap` of $g$ (`TorusModel.exists_conj`, using the injectivity of
`rationalCoordinates` and `rationalCoordinates_conj`). The automorphism
`conjIso` of $g$ carries the centralizer of `r.element` to that of
`m.point z` (`pointCentralizer_comap`). Both centralizers are
represented by torus inclusions, so `IsRepresentedBy.isoOfComap`
identifies the two tori as group schemes, and
`CommGroupScheme.isoOfGroupIso` makes this an isomorphism
`r.a.torus ≅ WeilGm.normOneCommGroupScheme` of commutative group
schemes (`TorusModel.nonempty_iso`). With `choice_parts`, the dual
calculation `normOne_kottwitzGroup` then gives a Kottwitz group of
order two (`torus_of_stable`).

## The trace equivalence

Let `I` be a trace index. `TraceIndex.stable_eq_cl` shows that a strong
representative whose rational matrix has trace $t$ lies in the class
`I.cl t`; this is the field `I.rational`, read through
`extendSection_closure`. Every nonsplit trace $t$ is the trace of a
torus point $\langle E,z\rangle$, since its fibre has two elements
(`I.card`); then `I.cl t = geometric z` by `I.cl_spec`, the class of
`m.rep z` (`TraceIndex.cl_mem_range`). So `I.strongClass` sends $t$ to
the strong class `I.cl t`. It is injective because `I.cl` is an
embedding. It is surjective because every strong representative `r`
has rational matrix of nonsplit trace $t$ (`strongRepresentative_nonsplit`),
and then `r.stable = I.cl t` (`TraceIndex.bijective_strongClass`, which
takes the nonsplit property as a hypothesis). The equivalence of the
statement is the resulting bijection, whose geometric class map is `I.cl`
by construction.
