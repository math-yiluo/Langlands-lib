# Reduction of the regular inner form statement to its inputs

The theorem `regularInnerForm_of_inputs` derives `RegularInnerFormStatement`
from six inputs. We describe the parts used here for an inner identification
$\psi$ from a quasi-split group $J$ to $G$ over $\bar F$, where $F$ is a number
field and $G$ is connected reductive with simply connected derived group.

* `QuasiSplitInnerIdentificationStatement` supplies $J$ and $\psi$ for any connected reductive $G$ over a field.
* `InnerStrongRepresentativeExistenceStatement` applies once every choice for $J$ has simply connected derived group. Each rational strongly regular elliptic representative of $G$ is geometrically conjugate to $\psi(\gamma_0)$ for such a representative $\gamma_0$ of $J$.
* `InnerCentralizerTransportStatement` applies to a rational point $x$ of $G$ geometrically conjugate to $\psi(\gamma_0)$, given a choice for $G$. It supplies a strongly regular elliptic representative at $x$ and an $F$-isomorphism of centralizer tori which acts on geometric points by $\operatorname{Int}(g) \circ \psi$ for some $g \in G(\bar F)$.
* `Singular.InnerFundamentalStatement` at universe level $0$ gives a Galois-equivariant isomorphism between the groups `atChoice` for arbitrary choices on two groups related by an inner geometric identification over a separable closure.
* The first conjunct of `Singular.GeometricTwistStatement` shows that the base-change isomorphism of an `InnerIdentification` of connected reductive groups is inner geometric.
* The last conjunct of `Singular.CentreTransportStatement` shows that an isomorphism of Galois representations with open kernels preserves `tauOne`.

The proof also uses `algebraicFundamentalGroupComparison` from
`Langlands.GroupScheme.AlgebraicFundamentalGroupComparisonProof`. The pages for
the first three inputs discuss Conrad, *Reductive group schemes*, Proposition
7.2.11, Kottwitz, *Rational conjugacy classes in reductive groups* (1982),
Theorem 4.1, and Kottwitz, *Stable trace formula: elliptic singular terms*
(1986), §9.6, respectively.

## Auxiliary results

* The lemma `isSimplyConnected_derived_of_inner` shows that given `e : InnerIdentification J G`, a `Choice` `b` of $J$ and a `Choice` `c` of $G$ with `c.derived` simply connected, `b.derived` is simply connected. Both derived inclusions remain derived subgroups after base change to $\bar F$ (`IsDerivedSubgroup.baseChange_algebra`). The base-change isomorphism of `e` carries one derived subgroup onto the other (`derivedSubgroup_comap_iso`), which gives an isomorphism of the derived groups over $\bar F$ (`IsRepresentedBy.isoOfComap`). Simple connectedness of `c.derived` passes to $\bar F$ (`isSimplyConnectedFieldExtension`), then along this isomorphism (`IsSimplyConnected.of_iso`), and descends to `b.derived` from the algebraic extension $\bar F$ (`IsSimplyConnected.of_algebraicExtension`). Applied to `InnerIdentification.refl G`, it shows that every `Choice` of $G$ has simply connected derived group once one has.
* The private lemma `StrongClass.rep_stable` shows that the stable class of the chosen representative `z.rep` is `z` itself.
* `InnerIdentification.image_injective` proves injectivity of `e.image`. If the classes of $\psi(\gamma_0)$ and $\psi(\gamma_0')$ agree, applying $\psi^{-1}$ (a group isomorphism, so it preserves conjugacy) shows that $\gamma_0$ and $\gamma_0'$ are conjugate in $J(\bar F)$, so the two stable classes agree by `StrongClass.rep_stable`.
* `RegularSetting.exists_discrepancy` proves that for every $\sigma$ the datum `S.datum z` has a discrepancy at $\sigma$ in the derived group. Take $u$ with $\sigma(\psi(x)) = u\,\psi(\sigma(x))\,u^{-1}$ from the field `inner` of `InnerIdentification`, and write $u = c\,h$ with $c$ central and $h$ in the image of the derived group (`IsConnectedReductive.exists_central_mul_derived`). Conjugation by $c$ is trivial, so conjugation by $u$ equals conjugation by $h$.

## The proof of `regularInnerForm_of_inputs`

**Existence.** For a choice `a` of a connected reductive $G$ with simply connected derived group, `QuasiSplitInnerIdentificationStatement` gives a quasi-split $J$ and `e : InnerIdentification J G`. The setting $(J,e,a)$ retains the specified choice `a`.

Fix now `S : RegularSetting F G`.

**Factors $\tau_1$.** For a choice `b` of $S.J$, `GeometricTwistStatement` shows
that the base-change isomorphism of `S.e` is inner geometric. Applying
`InnerFundamentalStatement` with $E=\bar F$ gives a Galois-equivariant
$\mathbb Z$-linear isomorphism from `b.atChoice E` to `S.a.atChoice E`.
`Representation.Equiv.mk` turns this into an isomorphism of `centreAction b`
and `centreAction S.a`. Both kernels are open by `centreAction_open`, so
`CentreTransportStatement` gives `groupTau b = groupTau S.a` by symmetry.
For a choice `c` of $G$, `algebraicFundamentalGroupComparison` gives the
bijective, Galois-equivariant comparison map `S.a.comparison _ c`. Applying
the same argument in this direction gives `groupTau c = groupTau S.a`.
The lemma `isSimplyConnected_derived_of_inner` gives simple connectedness
of the derived groups for all choices.

**Injectivity** is `InnerIdentification.image_injective`.

**Every representative is reached.** For `r : StrongRepresentative F G`, `InnerStrongRepresentativeExistenceStatement` gives `y : StrongRepresentative F S.J` with $\psi$ of its element conjugate to the element of `r`. Let `z` be the stable class of `y`. Its chosen representative is conjugate to `y` (`StrongClass.rep_stable`), $\psi$ preserves conjugacy (`MonoidHom.map_isConj`), and conjugacy is transitive, so `S.e.image z = r.stable`.

**Regular ellipticity.** To prove `IsRegularElliptic` for `S.datum z`, combine `S.quasi`, `S.reductive`, simple connectedness of the derived group of `z.rep.a`, the derived-subgroup property of `S.a`, `S.sc`, the centralizer and ellipticity fields of `z.rep`, and `RegularSetting.exists_discrepancy`.

**Transport.** For a rational $x$ whose geometric class is `S.e.image z`, `ConjClasses.mk_eq_mk_iff_isConj` turns the equality of classes into a conjugacy, and `InnerCentralizerTransportStatement` applied to `S.e`, `z.rep` and $x$, with the `Choice` `S.a` of $G$, gives the representative `r` with element $x$ and the data of `S.Transports z r`.
