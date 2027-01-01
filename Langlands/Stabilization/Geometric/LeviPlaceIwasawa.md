# Haar scale for the chosen local Iwasawa coordinates

`LeviPlaceIwasawaStatement` supplies a local measure comparison used
in the parabolic constant term for ordinary orbital induction. This is
a derived calculation for Arthur, *A stable trace formula I. General
expansions*, §1, pp. 16–22, (1.4), (1.6) and (1.7).

Take a rational parabolic of a global Levi embedding on a fixed source
component, a finite set of places, `LocalIwasawa` data $D$ and a place
$s$ in that set. In particular $D$ specifies a compact subgroup $K_s$
and assumes the Iwasawa factorization there. Write $j$ for the localized
Levi map, $r$ for `placeRadical` and $k$ for the map from $K_s$ into
the localized target component via `fromPlacePoints`.

* Let $dm,dg$ be arbitrary Haar measures on the localized source and
  target components, $du$ a Haar measure on the radical over the
  completion, and $dk$ the specified probability Haar measure on $K_s$.
  Then there is a unique $a$ satisfying `D.Scale s dm du dg a`, meaning
  $0<a<\infty$ and
  $$
    ((h,u,z)\mapsto j(h)(r(u)k(z)))_*(dm\otimes du\otimes dk)=a\,dg.
  $$
* For every localized Levi element $x$ there is a unique topological
  group automorphism $\beta$ of the radical over the completion with
  $r(\beta u)=j(x)^{-1}r(u)j(x)$ for all $u$.

The scale depends on the measures and the Iwasawa data. It is defined
before any choice of a conjugacy class or centralizer measure.
