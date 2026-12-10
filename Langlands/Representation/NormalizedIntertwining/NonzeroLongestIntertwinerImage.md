# Images of nonzero intertwiners to the reversed induction

Module `Langlands.Representation.NormalizedIntertwining.NonzeroLongestIntertwinerImage`.

`QuotientImage.IsUnitarySquareIntegrableBlocks T δ` packages the four block
hypotheses of `LanglandsQuotientImageStatement`. Each block is irreducible,
admissible, unitarizable and square-integrable.

`NonzeroLongestIntertwinerImageStatement` takes square-integrable unitary
blocks `δ`, parameters `s` ordered by weakly decreasing real part, and a
nonzero intertwining map from `I(δ, s)` to the induction with both lists
reversed. It asserts that the range, with its inherited action, is the
irreducible head of `I(δ, s)`. The condition `IsIrreducibleHead` requires
irreducibility and a quotient map with the same kernel as every irreducible
quotient map. The statement includes the empty block shape.

This is the representation-theoretic input to the image assertion in
Mœglin–Waldspurger, §I.2 (1), printed p. 609. The ordered induction has an
irreducible head by the Langlands classification. An irreducible image of a
map into the reversed induction must then be that head. The assertion here
asks for irreducibility of every nonzero such image and applies also when a
normalized value is known to be nonzero. [Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)
