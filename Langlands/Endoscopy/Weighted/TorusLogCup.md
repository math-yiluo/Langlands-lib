# Evaluating periods on geometric points

`TorusLogCup` derives a pairing for two complexes acted on by the same
group \(G\). It gives the exponential cup calculation relevant to the
local pairing in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue* I, I.6.3(13). Identifying it with an arithmetic pairing
requires further input, in particular when the dual parameter is given
on a Weil group.

Let \(X=[U\to V]\), and let \(p:L\to Y\) be a map of complexes on the
dual side. We require equivariant evaluation of \(\ker p_1\) on \(U\)
and of \(\ker p_0\) on \(V\), taking values in a common multiplicative
module \(M\). The two differentials must be adjoint under evaluation.
For a lift of the dual cycle, use the periods \(b,c\) of `TorusLogarithm`.
On a geometric cycle \((x,v)\) the two-cocycle is
\[
  (g,h)\longmapsto \langle b_g,g x_h\rangle
                      \langle c_{g,h},(gh)v\rangle .
\]

`boundary` derives the identities of `TorusCupBoundary` by evaluating
the period equations. In the first identity, adjointness moves the
differential on \(c\) to the geometric argument. `change` evaluates
the difference of two lifts and hence gives equality of classes.

For groups \(G,M\) in universe zero, `pairing` takes surjectivity of
both components of \(p\) and a character of \(H^2(G,M)\). It chooses
lifts and evaluates this character. `pair_eq` allows any other choice.
The proof of bilinearity uses multiplication of the geometric cycles
and of the lifts, respectively. Geometric boundaries give coboundaries,
and a dual boundary can be lifted to a boundary without changing the
two-cocycle. Values off the cycles are set to one.
