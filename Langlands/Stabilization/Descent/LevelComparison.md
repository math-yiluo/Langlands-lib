# Torus and inertia tests under endoscopic change of parameters

This is the level comparison used in the endoscopic part of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.3.7, p. 794. It treats the last two tests in VII.1.6, pp. 760–761,
using the change of parameters in VII.1.7 (3)–(4), pp. 764–765.

## Local tests

At a finite place \(v\), `LevelChart` supplies the origin \(e_0\) and
the characters used to test integrality in the pinned torus. Its `orbit`
consists of the parameters presented by \((t,e_0)\) for which every
specified character takes a unit value. This models
\(\mu(\tilde K_v)=T^*(\bar{\mathfrak o}_v)\mu_0\) of VII.1.5, p. 760,
when these characters test membership in the integral torus. Weyl
invariance as in VII.1.5 (6) and trivial inertia action on the ambient
Weyl group are hypotheses.

The quotient `Stab` uses pairs before the choice of a positive system,
as in VII.1.1 (3)–(4), pp. 749–750. `Integral` asks for a representative
with \(\mu\) in the indicated orbit. `Inertial` asks that some
representative have \(\omega(I_v)\subset W(\mu)\), using the absolute
inertia subgroup of the completion. Here `central` denotes the Weyl group
\(W(\mu)\) of the connected centralizer. Both conditions are equivalent
to their tests on any representative. For a representative whose inertia
values lie in a subgroup \(H\) meeting \(W(\mu)\) trivially, the second
test is equivalent to \(\omega|_{I_v}=1\). In the positive normalization
one takes the stabilizer of the positive system for \(H\). The statement
uses its trivial intersection with \(W(\mu)\) as an explicit hypothesis.

`Compatible` requires an endoscopic change over the same field, with
its torus bijection carrying one integral orbit onto the other and its
shift trivial on inertia. Then (nr3) is equivalent on the two sides, and
(nr4) for the endoscopic parameter implies (nr4) for its image.

## Global consequence

`OutsideChanges` supplies these charts and compatible changes off \(V\),
commutation with localization, and the intersection criterion from
VII.1.6 (i)–(ii). The latter identifies `GoodLevel` under `Good` with
(nr3) and (nr4) at all omitted places. If \(X\) is the image of \(X'\),
\(S(X)\subseteq V\) and \(S(X',\tilde K')\subseteq V\), then
\(S(X,\tilde K)\subseteq V\). The second containment in the hypotheses
already includes the root tests for \(X'\).
