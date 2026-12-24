# Separation and absolute convergence from canonical discrete traces

`CanonicalSeparationStatement` is a reduction of the height-zero formula and
fixed-radius sum in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.5.1, pp. 1204–1206. In particular the absolute summability in
this statement is an analytic assertion in addition to the grouping on p. 1206.

Given ordinary height coordinates, the statement supplies induction data in the
specified smooth dimension, with a common Iwasawa compact, and one finite family
of proper Levi sources. `ProperFamily.HasCanonicalTraces` asks for
`CanonicalDiscreteTraceClass` on the group and on each of these Levis. In each
case this concerns smooth compactly supported tests on the whole **ordinary**
discrete spectrum of the canonical quotient.

Under those hypotheses `ProperFamily.Separates` gives two conclusions.

* `SeparatesAtEveryLabel` gives the selected canonical compression and proper
  orbit sum on a height-zero slice. It includes the change of label by the split
  character, trace class of the proper fibre operators and agreement with the
  integral of the proper sum for the standard intertwining operators.
* For an archimedean Cartan frame, a level outside the finite set preserved by
  the twist, and a character trivial on that level, the coefficients sum
  absolutely over invariant pairs at each infinitesimal radius. Each pair
  consists of an infinitesimal character and a character of the away level
  Hecke algebra. `heckeLabel` uses the zero extension of this Hecke character.
  The summand uses the proper terms assembled at its own label, as in the first
  conclusion. The sum is `atRadius` on the image of **all** pairs, for any
  reference label used to assemble its proper terms.

`SeparatesTwist` gives both conclusions on a family with the same source groups,
parabolics and untwisted actions. The theorem treats the ordinary datum and all
normalized data whose twists are induced by algebraic automorphisms and whose
characters are continuous and trivial on rational points. It also states the
simultaneous ordinary and pinned result for $GL_n$ in every positive rank using
a one-dimensional ordinary height coordinate. The canonical trace hypotheses
remain explicit in both assertions.
