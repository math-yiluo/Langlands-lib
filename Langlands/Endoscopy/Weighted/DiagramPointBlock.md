# Orthogonal point blocks on the geometric and dual sides

This is a derived part of the reflection approach to the normalization
comparison motivated by Mœglin–Waldspurger I.6.3 (13). Throughout the
block constructions the original diagram twist preserves `D.simple`
(hypothesis `hb`), and `w` is an adjacent chamber at direction $i$.

`onHighest` restricts a permutation preserving the restricted characters
to the fibre of highest lifts. `twist_restrict` verifies this condition
for both the original twist permutation and its inverse. The constructions
use the pullback permutation of the given `AbsoluteTorus` and require it
to preserve the restrictions.

`geometricBlock` uses the action of `wallReflection` on the character
and cocharacter lattices. The absolute torus must realize those actions
at the element under consideration. `highest_orthogonal` eliminates the
off-diagonal Cartan entries and `highest_sections` supplies the section of
adjoint evaluation. The full character formula `wall_weight` and negation
of the highest coroots give the hypotheses of `AbsoluteTorus.block`.
`dualBlock` performs the construction with the flipped datum, exchanging
the two actions, transposing the Cartan entries and using the other
section from the same theorem.

The diagonal lemmas assume that each signed coroot value is an evaluation
of the corresponding lattice norm at some parameter. They use that
parameter on the constant tuple, which the twist fixes. The product then
has the required value by `highest_norms`. Finally `geometricPoint` and
`dualPoint` use the two projected sections on their respective side and
the chamber to form a `PointBlock`. Each still requires trivial scalar
action and the `WordParameter` identity for the actual normalizer words.
