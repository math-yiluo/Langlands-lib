# Local Picard action and the mark off the modifying discs

These constructions use the disc product and the fixed integral reference
sections of `DiscLoopFactors`. At each disc take the Picard group law on
classes of framed centralizer torsors and its action on the twisted
Springer fibre. `loopGroup` is the product of those commutative groups.
`loopAction` uses the operation `loopSmul` of the loop arrow formula.
The identity and multiplication laws follow by evaluating at each disc
and using the two laws of `DiscLoop.sectionAction`.

For a section of the curve factoring through the complement of the discs,
`loopSection` evaluates the canonical open trivialization of the glued
torsor at that section. More explicitly, `DiscFrames.glueFrame` identifies
the restriction of the gluing with the restriction of the trivial torsor.
Transport the unit section along the inverse identification, use the
adjunction for pullback to the complement and restrict to the mark.
`markedLoop` records the resulting framed torsor. This construction alone
does not assert multiplicativity on rigidified classes.
