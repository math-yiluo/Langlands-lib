# Evaluation on the line bundle twist of the regular centralizer

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.5, p. 98,
uses §2.4.7 to identify the fibre of the regular centralizer at a marked
regular semisimple point with the fixed torus. This is the identification
used to modify a torsor by a cocharacter. `TwistedTorusChartStatement`
is a derived descent statement for this identification, with the Weyl
and outer changes of frame needed in §§4.10 and 5.5.

Start with the regular open and toral cover of an outer form `A`. A
scheme `P` with a universal frame `s` represents the torsor of outer
frames. The group `J` on the base of the cover has an action `σ` on
its total space over the scalar action on the base. `GroupDilation`
requires these maps to act by homomorphisms on fibres. The input
`RegularTorusChart` identifies sections of `J` in any regular toral
lift and outer frame with homomorphisms from the character lattice to
units, naturally on all test schemes. It must satisfy two laws.

* `RespectsDilation` says that scaling the parameter, lift and group
  point by the same unit leaves evaluation unchanged when the outer
  frame is fixed.
* `RespectsDeck` uses the right action on pairs from the convention
  of `ToralTwist.CameralTorus.change`. For a constant label
  $q=(w,\theta)$, `RegularTorusFrame.move` acts on the lift by $w^{-1}$
  in the **original** frame and on the frame by the deck map for
  $\theta^{-1}$, that is, right multiplication by $\theta$. Evaluating
  a character $\chi$ in the resulting frame gives the original
  evaluation at $(w\,a(\theta))\chi$.

The conclusion gives a unique chart with the prescribed local formula
and the same deck law for the twisted Weyl action. Its open, cover and
group are `E.twistedRegular D`, `E.twistedCover D` and `h.commGroup`
for the scalar twists of the total space and base. In any frame of the
line bundle `D`, `RegularTorusFrame.untwist` takes the toral coordinate
of the lift and preserves the outer frame. `IsLineTwist` requires the
new evaluation to be exactly the input evaluation there on the group
point supplied by `h.coord`. Changing a line frame simultaneously
scales both coordinates, which explains the scalar invariance hypothesis.
The construction of the initial chart for a particular centralizer is
separate from this statement.
