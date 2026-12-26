# Reductions with sections extending a frame

This module proves the two hypotheses of `MarkedReduction.bijective_of_covers`
for a closed mark with unique congruence lifting. Here `Lifting z f` says the
following for a morphism \(f\) and a mark \(z\). On a test object flat over
the base, every point of the target that agrees along \(z\) with the image
of a point of the source lifts uniquely to the source.

`Lifting.pullback` shows that unique congruence lifting is preserved by flat
base change. For a flat morphism \(b:U\to S\) and a pullback square
exhibiting \(w\) as the base change of the mark \(z\), lifting along \(z\)
gives lifting along \(w\) for the pulled back morphism. The proof moves test
objects over \(U\) to test objects over \(S\) through the adjunction between
`Over.map b` and `Over.pullback b`.

## Comparing two reductions

Let \(\varphi:G\to H\) be a homomorphism of group schemes with \(G\) flat
and unique congruence lifting along \(z\). Let \(P\) and \(R\) be
\(G\)-torsors with maps \(a:P\to Q\) and \(b:R\to Q\) along \(\varphi\) to
an \(H\)-torsor \(Q\). Fix a frame \(m\) of \(Q\) along \(z\).
`iso_of_adapted` takes sections \(p\) of \(P\) and \(r\) of \(R\) over a
flat surjective cover \(U\), locally of finite presentation. If the images
\(a\circ p\) and \(b\circ r\) both extend \(m\), then \(P\cong R\).

The difference \(d:U\to H\) of \(b\circ r\) and \(a\circ p\) agrees with the
identity along \(z\). Lifting gives a unique \(v:U\to G\) with
\(\varphi\circ v=d\). The corrected section \(v\cdot r\) has the same image
in \(Q\) as \(p\). `iso_of_local` then gives the isomorphism.

## Constructing a reduction

`lift_adapted` assumes \(G\) affine and smooth, \(H\) smooth, the mark a
closed immersion and \(Q\) quasi-compact. From a frame \(m\) of \(Q\) along
the mark it constructs a \(G\)-torsor \(P\), a map \(P\to Q\) along
\(\varphi\), and a section \(u\) of \(P\) over a flat surjective cover \(U\),
locally of finite presentation, whose image extends \(m\).

1. The torsor \(Q\) is smooth over the base, so `extends_of_smooth` extends
   \(m\) to a section \(q\) of \(Q\) over a cover \(U\) of this kind.
2. The transition function \(g_0:U\times U\to H\) is the difference of the
   two pullbacks of \(q\). It agrees with the identity along the mark, so it
   lifts uniquely to \(\xi_0:U\times U\to G\). By uniqueness of lifts on
   \(U\times U\times U\), the lift \(\xi_0\) satisfies the cocycle identity.
3. `CocycleFppfDescent.exists_torsor` gives a \(G\)-torsor \(P\) with a
   section \(u\) over \(U\) whose differences are given by \(\xi_0\).
4. For a point \(x\) of \(P\) and a point \(c\) of \(U\), let \(g\) be the
   point of \(G\) with \(g\cdot u(c)=x\). On \(P\times U\) the formula
   \((x,c)\mapsto\varphi(g)\cdot q(c)\) is independent of \(c\), since
   \(\varphi\circ\xi_0\) is the transition function \(g_0\) of \(q\).
   The projection \(P\times U\to P\) is an effective epimorphism, so the
   formula descends to a map \(f:P\to Q\) (`CocycleTorsor.exists_desc`).
   The map is equivariant along \(\varphi\) by
   `CocycleTorsor.hom_ext_of_effectiveEpi`, and \(f\circ u=q\) extends \(m\).

## The curve

`coverLifts` applies `lift_adapted` in a family of curves over a parameter
scheme \(S\). The private lemma `mark_isPullback` identifies the mark of the
family as a base change of the mark of the curve. So the mark of the family
is a closed immersion, and lifting holds for it by `Lifting.pullback`. The
base changed groups keep their smoothness and affineness. Torsors in
`Bun` are affine, hence quasi-compact. This proves
`MarkedReduction.CoverLifts`.

`adaptedDetermines` proves `MarkedReduction.AdaptedDetermines`. The
reduction \(R\) is smooth, so `extends_of_smooth` extends its frame \(n\) to a
section over a second cover \(U'\). Pulling both sections back to
\(U\times U'\), `iso_of_adapted` applies.
