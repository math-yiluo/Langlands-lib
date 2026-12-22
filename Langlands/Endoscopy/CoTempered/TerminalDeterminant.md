# Determinant commutation on assigned terminal models

`TerminalDeterminantStatement` relates the full spectrum used in the
packet table to the index-two terminal functor. For a row with regular
Haar measure, an index-two presentation of the identity subgroup, a
determinant twist `d` of the spectrum and an admissible irreducible class
`π`, the conclusion is

\[
 M.\mathrm{dual}(d\pi) = d(M.\mathrm{dual}(\pi)).
\]

`TerminalDeterminant.Pair` requires a common terminal complex and degree
for the two classes, with a common character trivial on the identity
subgroup. For each class, `ComponentAssignment.Summand` asks for the
signed trace computation on the assigned model, admissibility and
irreducibility of the terminal image, a nonzero intertwiner on the
identity subgroup, and the outer trace comparison with this character.
The degree and correction can vary from pair to pair.

This is an internal comparison for applying the co-tempered packet action
in AGIKMS §6.3. Its inputs come from the index-two construction of Aubert
duality and the determinant action on full representations. In particular
`TerminalData.twistIso` intertwines the true quotient twist with the full
terminal functor, and the common character cancels when comparing the two
assigned images. The statement does not assert the trace hypotheses for
arbitrary choices of `M`.
