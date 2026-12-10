# Base change of the global compatible action scheme and its quasi-compactness

Let \(S\) be a scheme with a map \(s\colon S\to\operatorname{Spec}\mathcal
O_{K,T_0}\) to the \(T_0\)-integers of the CM field \(K\), let \(B\) be an
abelian scheme over \(S\) with a dual witness \(W\) and a homomorphism
\(\lambda\colon B\to B^\vee\), and let \(f\) be a polynomial over \(\mathcal
O_{K,T_0}\) in the integral basis of the Harris order \(\mathfrak O\). The
Library's `GlobalCompatibleAction` is the condition on an action
\(a\colon\mathfrak O\to\operatorname{End}(B)\) that
\(\lambda\circ a(x^*)=a(x)^\vee\circ\lambda\) for every \(x\in\mathfrak O\),
together with the Lie determinant condition for \(f\). For \(S\) locally
Noetherian and a separated, locally of finite type scheme \(R\) over \(S\)
representing the relative endomorphisms of \(B\) on locally Noetherian tests,
`globalRelativeActionLocus` is the scheme \(Z\) over \(S\) that classifies these
actions on the pullbacks of \(B\) to locally Noetherian tests
(`globalRelativeActionLocusHomEquiv`).

## Base change

Let \(b\colon S'\to S\) be a morphism. For a scheme \(T\) over \(S'\), the
abelian scheme \(B\) can be pulled back to \(T\) directly along \(T\to S'\to S\)
or in two steps, first to \(S'\) and then to \(T\); the Library's
`relativeEndBaseChangeEquiv` identifies the endomorphism rings of the two
pullbacks. `globalCompatibleAction_baseChange_iff` says that an action of
\(\mathfrak O\) on the direct pullback, with the pulled-back \(\lambda\),
satisfies the two conditions exactly when the transported action on the
successive pullback, with \(\lambda\) pulled back in two steps, satisfies them.
The proof applies `globalCompatibleAction_iso` to the comparison isomorphism
`baseChangeCompIso` of the two pullbacks, which intertwines the two actions by
`relativeEndBaseChangeEquiv_intertwines` and the two pullbacks of \(\lambda\) by
`DualWitness.pullbackMap_comp`.

Now let \(S\) and \(S'\) be locally Noetherian, let \(R\) represent the relative
endomorphisms of \(B\) on locally Noetherian tests over \(S\), and let \(R'\)
represent those of the pullback \(B_{S'}\) on locally Noetherian tests over
\(S'\). Write \(Z\) for the compatible action scheme of \((B,W,\lambda)\) built on
\(R\), and \(Z'\) for that of the pullback \((B_{S'},W_{S'},\lambda_{S'})\) over
\(S'\) with the structure map \(S'\to S\to\operatorname{Spec}\mathcal
O_{K,T_0}\), built on \(R'\). For a locally Noetherian test \(Q\) over \(S'\),
`globalRelativeActionLocusBaseChangeEquiv` is the bijection between maps from
\(Q\) to the pullback \(Z\times_S S'\) over \(S'\) and maps from \(Q\) to \(Z'\).
It is the composite of the adjunction between composing with \(b\) and pulling
back along \(b\) (`Over.mapPullbackAdj`), the classification of maps into \(Z\)
from \(Q\) viewed over \(S\), the transport of actions by
`relativeEndBaseChangeEquiv` (a bijection on compatible actions by
`globalCompatibleAction_baseChange_iff`), and the inverse of the classification
of maps into \(Z'\). `globalRelativeActionLocusBaseChangeEquiv_comp` shows that
this bijection is natural in the test: it uses the naturality of the adjunction,
of the two classifications (`globalRelativeActionLocusHomEquiv_comp`) and of
`relativeEndBaseChangeEquiv` under restriction
(`relativeEndBaseChangeEquiv_restrict`).

The pullback \(Z\times_S S'\) is locally of finite type over the locally
Noetherian scheme \(S'\), hence locally Noetherian
(`pullback_globalRelativeActionLocus_isLocallyNoetherian`), so both
\(Z\times_S S'\) and \(Z'\) are tests. `globalRelativeActionLocusBaseChangeIso`
is the resulting isomorphism \(Z\times_S S'\cong Z'\) over \(S'\): its two maps
are the images of the identities under the bijection and its inverse, and the
naturality of the bijection gives the two composites. In particular the
isomorphism class of the compatible action scheme over \(S'\) does not depend on
the representing scheme chosen for the relative endomorphisms.

## Quasi-compactness over the cubic cover

Let \(S\) be locally Noetherian with a map \(s\) to \(\operatorname{Spec}\mathcal
O_{K,T_0}\), and let \(a\) be a polarized full finite-level datum
(`Datum P S g d m`) with
\(d>0\). The Library's `Datum.cubicGraphEndomorphismRepresentation` is a
separated, locally of finite type scheme over \(S\) representing the relative
endomorphisms of the abelian scheme of \(a\), glued over the open cover of \(S\)
by the affine frames of the canonical cubic (`Datum.affineCubicFrameCover`) from
the graph piece presentations `Datum.cubicGraphEndomorphismPieces`. The
instances `cubicGraphEndomorphismRepresentation_locallyOfFiniteType` and
`cubicGraphEndomorphismRepresentation_isSeparated` record these two properties
of its structure map.

`quasiCompact_globalRelativeActionLocus_cubic` shows that the compatible action
scheme \(Z\) of the abelian scheme of \(a\), with the dual witness and the
polarization of \(a\), built on this representation, is quasi-compact over
\(S\). Quasi-compactness is local on the target, so it suffices to check it
after pullback to each chart \(\operatorname{Spec}R_i\) of the affine cubic
cover. By `globalRelativeActionLocusBaseChangeIso` the pullback of \(Z\) is
isomorphic over \(\operatorname{Spec}R_i\) to the compatible action scheme of
the pulled-back datum built on the graph piece presentation of the chart, and
that scheme is quasi-compact over \(\operatorname{Spec}R_i\) by
`GlobalBoundedAction.quasiCompact_globalRelativeActionLocus` (module
`HarrisGlobalBoundedAction`). An isomorphism is
quasi-compact, and so is the composite.

## Source

Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. 5 (1992), §5, printed pp. 391–392, reduces the representability of the
moduli problem for small level to relative representability over Mumford's
moduli space, and deduces that the moduli scheme is of finite type over
Mumford's space. The base change of the action scheme and the reduction of its
quasi-compactness to the affine charts of the cubic cover are standard
arguments; this route is derived and does not appear in the source.
