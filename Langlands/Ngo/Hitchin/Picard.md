# Picard fibres and changes of framing

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §§4.3.1–4.3.2 on p. 58 and §§4.5.6–4.5.7 on pp. 62–63, defines
$J_a$, its torsors and their rigidifications at a marked point. The source is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## The two fibres

Write $Y=S\times_B X$. Let $C$ be a scheme over $X$ and $a:Y\to C$ a
parameter over $X$. Given a commutative group scheme $J$ over $C$,
`centralizer X J a` is $J_a=a^*J$. It is smooth when $J$ is smooth, by base
change. In the application $C=\mathfrak c_D$ and $J$ is the descent of the
regular centralizer with the line bundle twist. `Picard X J a` is the
groupoid of left fppf $J_a$-torsors on $Y$. `HiggsFiber X a χ h` is the
full groupoid of Higgs pairs with characteristic $a$ for the invariant map
$χ$ with invariance proof $h$. Since the target of the characteristic
functor is discrete, its fibre condition is equality of the sections.

## Framing a torsor

For a scheme $Z$ over $Y$, `FramedTorsor H Z` consists of a torsor for $H$
and a lift of $Z$ to the torsor. The arrows carry one lift to the other.
For a mark $x:S\to X$ over $B$, `rigidifiedPicard X J a x` uses this
groupoid with $H=J_a$ and $Z$ the test scheme over $Y$ given by the graph
of $x$. `framingEquiv` identifies a lift with a section of the torsor
pulled back to the mark, by the pullback adjunction. Such a section is the
choice of origin giving a trivialization of a torsor.

The group of $Z$-points of $H$ acts on the framed objects by translating
the lift. Equivariance of torsor isomorphisms makes each translation a
functor. For any fixed isomorphism of the underlying torsors there is a
unique translation carrying the transported lift to the target lift, by
simple transitivity on test points. `framingGroupEquiv` uses the
multiplicative pullback adjunction to identify this group with the sections
of $x^*J_a$ along the mark. This gives `changeFraming`.

The definitions make sense before restriction to the marked regular open.
They describe fibres and changes of framing. They do not establish the
Picard action on Higgs pairs, representability of the framed groupoid on
that open, or the quotient stack assertion of Proposition 4.5.7.
