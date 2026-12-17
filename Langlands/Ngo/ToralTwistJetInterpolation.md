# Jet interpolation for the twisted characteristic base

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), proof of Proposition 5.7.2, printed p. 103 (source
`ngo-2010-fundamental-lemma-published`), uses that for $\deg D$ large the linear
map from the space of sections $\mathcal A$ of $\mathfrak c_D$ to
$\prod_i\mathfrak c(\bar{\mathcal O}_{x_i}/\epsilon^{N_i}\bar{\mathcal O}_{x_i})$
is surjective, for distinct geometric points $x_i$ of $X$. The module
`Langlands.Ngo.Hitchin.JetInterpolation` states this, together with a flat form on
the scheme of sections, for an arbitrary family of schemes over the curve indexed by
line bundles. This file states it for the actual family $\mathfrak c_D$, in the
quasi-split setting of Ngô §1.3.3 and the introduction of §4. It contains one
definition and does not prove it.

## The family $\mathfrak c_D$

Fix a field $k$, a group scheme `G` over $k$ with affine structure morphism, a split
pinning `p` of `G` and an identification `e : RootPairing.Equiv p.rootDatum P` of
its root datum with a root datum `P`. The outer form is given by an étale right
torsor `ρ` over the curve under a group `Γ` acting on `P` through `a : Γ →* P.Aut`.
`PreservesPinningBase p e a` requires every automorphism in the image of `a` to
preserve the simple roots of `p`, transported along `e`; this is Ngô's condition that
the outer twist comes from automorphisms preserving the pinning. `A : ToralTwist X.hom ρ a`
is the twisted toral cover over the curve, `δ : ToralDilation k P` a scalar action on
the split toral quotient, and `E : A.Dilation δ` the scalar action on the twisted
cover lifting it. `E.baseAction` is the action of the multiplicative group on the
twisted toral quotient `A.base.bundle`, the twisted characteristic base, and
`Hitchin.Dilation.ofGm E.baseAction` is the corresponding dilation. Its scalar twist
by a line bundle `D` on $X$,
`Hitchin.twistedBundle (Hitchin.Dilation.ofGm E.baseAction) D`, models
$\mathfrak c_D$, which Ngô defines in the introduction of §4 as the twist of
$\mathfrak c$ by the $\mathbb G_m$-torsor attached to $D$.

## Statement

`ToralTwistJetInterpolationStatement`: for $k$, `G`, `p` as above with
`GoodCharacteristic k p.base`, every `e`, every curve `X` over $k$ that is smooth of
relative dimension one, proper and geometrically connected, every torsor `ρ` over `X`
and every `a` with `PreservesPinningBase p e a`, and every `E : A.Dilation δ`, the
family $D\mapsto\mathfrak c_D$ satisfies both `Hitchin.JetInterpolation X` and
`Hitchin.FlatJetEvaluation X`.

Spelled out from those definitions: for all bounds $r$ and $L$ there is an integer
$d_0$ such that for every line bundle $D$ with `Scheme.Modules.degree k D.obj` at
least $d_0$, every algebraically closed field $K$ over $k$, every family of $n\le r$
formal discs of $X_K$ with pairwise distinct centres, every jet length $N\le L$ and
all trivializations of $\mathfrak c_D$ over the discs, every family of truncated
coefficients is the jet tuple of a section of $\mathfrak c_D$ over $X_K$; and, with
the same uniformity, for every $k$-scheme representing the sections of
$\mathfrak c_D$, jet evaluation is a flat morphism from its base change to $K$ to the
affine space of jet coefficients, compatible with jet tuples at all field-valued
points. Base change to an algebraically closed field $K$ includes the geometric
generic point of a configuration of points.

The statement concerns $\mathfrak c_D$ itself, so all degrees of the invariant
generators and the outer twist are included; in the derivation below they enter
through `ToralTwist.Linearization`, whose summands are indexed by the principal
degrees with weights `kostantWeight p`.

## Relation to other statements

The statement is the conjunction of the conclusions of
`Hitchin.LinearJetInterpolationStatement` and
`Hitchin.LinearFlatJetEvaluationStatement` for this family. Their hypothesis
`Hitchin.IsLinearCoefficientFamily X` for $D\mapsto\mathfrak c_D$ follows from
`ToralTwistLinearizationStatement.hasWeightedLinearization`, which gives
`Hitchin.HasWeightedLinearization (Hitchin.Dilation.ofGm E.baseAction)` under the
hypotheses above, together with `Hitchin.HasWeightedLinearization.isLinearCoefficientFamily`
and `Hitchin.WeightedTwistStatement`.

Relative to the printed text, every line bundle of degree at least $d_0$ is allowed,
not only squares $D=D'^{\otimes 2}$ as fixed by Ngô in §4, the trivializations over the discs are arbitrary,
and one jet length $N\le L$ is used at all points (the printed lengths $N_i\le L$
reduce to $N=L$ by truncation).
