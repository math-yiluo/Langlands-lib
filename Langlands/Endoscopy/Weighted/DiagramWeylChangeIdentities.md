# The identities of the change of diagram for any integral Weyl lifts

`Langlands.Endoscopy.Weighted.DiagramWeylChange.change` proves that every choice
`I : DiagramIntegralWeyl A M N` of integral lifts of a
[geometric Weyl move](DiagramIntegralWeyl.md) satisfies `I.Change`, the third
part of [`DiagramWeylChangeStatement`](DiagramWeylChange.md). The argument is the
change of diagram in Waldspurger, *A propos du lemme fondamental pondéré tordu*,
§5.2, pp. 149–150, with the diagram relations of *L’endoscopie tordue n’est pas
si tordue*, manuscript of 15 May 2006, p. 26, (3)–(6).

All points are taken over \(\Omega=F^{\rm sep}\). Write \(\pi_C\) for the map from
the fixed group cover to \(G\) (through \(p\), \(i\) and the inclusion), \(\pi_M\)
for the map from the cover of \(M\) to \(G\), \(t:T(\Omega)\to G(\Omega)\) for the
torus embedding and \(\alpha\) for the action of \(\theta\) on \(T\). Set
\[
 G_0=\pi_C(g_0),\quad N'=\pi_C(n),\quad A'=\text{the image of } a \text{ in } G
 \ (\texttt{twistImage}),
\]
so that, by `last_eq`, `difference_eq`, `total_eq` and `total_eq'`,
\[
 \pi_M(\texttt{last})=G_0^{-1}N'^{-1}G_0A',\qquad
 \pi_M(\texttt{difference})=G_0\,\pi_M(\texttt{last})\,G_0^{-1},\qquad
 \texttt{total}=G_0A'=N'\,\pi_M(\texttt{difference})\,G_0 .
\]

## General lemmas

The section `Sections` holds statements about points of group schemes over a
field extension \(K/F\). Write \(\iota:W\to S\) for the map called `w` in
the centralizer lemmas and \(s:S\to G\) for the torus map. Thus `w ≫ s`
is \(s\circ\iota:W\to G\).

- `sectionOver_eq`, `sectionOver_mul`, `sectionOver_inv`, `sectionOver_map`
  compute `GeometricLie.sectionOver` on products, inverses and images.
- `conjugatesTori_trans`, `conjugatesTori_symm` and `conjugatesTori_map` show
  that the identities `GeometricLie.ConjugatesTori` compose, invert and push
  forward along a homomorphism; `conjugatesTori_self` shows that the image
  \(j(x)\) of a point of a commutative group scheme under \(j\) conjugates \(j\)
  to itself by the identity.
- If \(s\) represents the centralizer of \(s\circ\iota\), `exists_of_centralizes`
  shows that a point whose inner automorphism fixes the base change of
  \(s\circ\iota\) is the image
  under \(s\) of a point of \(S\). The proof base-changes the representation of
  the centralizer.
- `ext_inv_hom` and `ext_injective`: for an isomorphism \(c\) of base-changed
  tori, \(c^{-1}(c(y))=y\) on points and \(c\) is injective on points.
- `innerIso_hom_inv_cancel`: the inner automorphisms by a point and by its inverse
  cancel.
- `centralizes_of_chain` assumes that \(a\) acts on \(s\circ\iota\) by `act`,
  \(g\) carries \(s\) to \(t\) through \(c\), and \(n\) acts on \(t\) by \(v\).
  If \(c\circ\iota\) intertwines `act` with \(v\) after base change, the inner
  automorphism by \(g^{-1}n^{-1}ga\) fixes \(s\circ\iota\) after base change.

The section `Twisted` concerns a twisted space with left and right actions:
`right_eq_left_ad`, `conj_left_ad` (`B.conj z` sends \(x\delta\) to
\(z^{-1}x\,\mathrm{ad}_\delta(z)\,\delta\)), `conj_injective`, and
`conj_eq_of_ad` (if \(\mathrm{ad}_p\) fixes \(z\), then `B.conj z` fixes \(p\)).
The injectivity proof uses [`MatchingFibresCount.conj_one`](MatchingFibresCount.md).

## Integrality

`first_unit`, `second_unit` carry integral points through the two lifts, and
`proj_unit` carries integral points of the cover of \(M\) to integral points of
\(M\). Hence `difference_unit` and `last_unit`: both new conjugators are integral.

## The torus points

`actsA_image` transports the action of \(a\) on \(W\) along the inclusion of
the twisted centralizer into \(G\). The commuting square `Q.torus.square`
identifies the resulting map \(W\to G\) with \(s\circ\iota\), where
\(\iota\) is `Q.torus.w`. Thus \(A'\) acts on \(s\circ\iota\) by `A.action`.
Using the identification of \(s\) and \(t\) by \(G_0\), the action of \(N'\)
on \(t\) and the compatibility of the move, `centralizes_of_chain` gives
`last_centralizes`. It says that \(\pi_M(\texttt{last})\) centralizes
\(s\circ\iota\). By `exists_of_centralizes` this point is \(s(s_p)\) for a
point \(s_p\) of \(S\). Set \(t_p=c(s_p)\). The identification \(c\)
gives \(t(t_p)=G_0\,s(s_p)\,G_0^{-1}=\pi_M(\texttt{difference})\). Both torus
points are integral: \(s_p\) and \(t_p\) lie in the integral models of \(S\) and
\(T\), whose integral points are the preimages of the integral points of \(G\).

## The twisted point

`ad_origin`: \(\mathrm{ad}_\delta\) is \(\theta\).
[`DiagramWeylQuotient.theta_fixes`](DiagramWeylQuotientProof.md) says that \(\theta\) fixes the
image of the fixed group cover, because that group is the neutral component of
the fixed points. `theta_torus`: \(\theta(t(x))=t(\alpha(x))\). `ad_base_twistImage`:
\(A'\) is fixed by \(\mathrm{ad}_\eta\), since \(\mathrm{ad}_\eta\) is the twisted
automorphism and it fixes the twisted centralizer.

- `transform_eq`: `B.conj` with argument \((G_0A')^{-1}\) takes \(\eta\) to
  \(\nu\dot\theta\), since `B.conj` with argument \(A'^{-1}\) fixes \(\eta\) and
  the original diagram takes \(\eta\) to \(\nu\dot\theta\) through \(G_0\).
- `conj_step`: if \(t(t_p)=\pi_M(\texttt{difference})\), `B.conj` with argument
  \((N'\,\pi_M(\texttt{difference}))^{-1}\) sends \(x\dot\theta\) to
  \(w(t_p\,x\,\alpha(t_p)^{-1})\dot\theta\). This uses `conj_left_ad`, the
  action of \(n\) on \(t\) by \(w\), `ad_origin`, `DiagramWeylQuotient.theta_fixes` and `theta_torus`.
- `coordinate_fixed`: writing the same transform through
  \(\texttt{total}=N'\,\pi_M(\texttt{difference})\,G_0\) and comparing gives
  \(w(t_p\,\nu\,\alpha(t_p)^{-1})=\nu\), by injectivity of left translation and
  of \(t\).
- `projection_iff`: the changed projection and identification are
  \(w'^{-1}\circ\xi\circ w^{-1}\) and \(w'^{-1}\circ d\), so
  \(\xi'(y)=d'(z)\) exactly when \(\xi(w^{-1}y)=d(z)\).

## The theorem

`change` assembles the fields of `DiagramIntegralWeyl.Change`. As \(T\) is
commutative, `coordinate_fixed` gives \(w^{-1}(\nu)=t_p\alpha(t_p)^{-1}\nu\) and,
for the new coordinate \(x'=\nu\,w(\nu^{-1}x)\),
\(w^{-1}(x')=t_p\alpha(t_p)^{-1}x\) and \(w(t_p x\alpha(t_p)^{-1})=x'\). The element
\(t_p\alpha(t_p)^{-1}\) lies in the kernel of \(\xi\) by the kernel description of
\(\xi\) (`D.quotient`). Then:

- the integrality fields come from the lemmas above and the integrality of the
  original diagram;
- the conjugation identities for \(m^{-1}h\) and \(ng_0\) come from
  `conjugatesTori_trans` and `conjugatesTori_symm`; the final conjugator acts on
  \(S\) by the identity (`conjugatesTori_self`);
- the toral field is \((s_p,t_p)\) with the equation for \(w^{-1}(\nu)\);
- `transform` is `transform_eq`;
- `image`: \(\xi'(\nu)=d'(e)\) follows from `projection_iff`, the kernel of \(\xi\)
  and \(\xi(\nu)=d(e)\) in the original diagram;
- `family`: the old product takes a twisted point to \(x\dot\theta\) exactly when
  the new one takes it to \(x'\dot\theta\), by `conj_step` and injectivity of
  conjugation; and \(\xi(x)=d(z)\) if and only if \(\xi'(x')=d'(z)\), by
  `projection_iff` and the kernel of \(\xi\).
