# Proof of the arithmetic transport formulas

The theorem `arithmeticAction` proves `ArithmeticActionStatement`, the change
of cameral lift and the arithmetic compatibilities of the component
computation of Ngô, §3.9.

## Relabelling

`arithmeticAction` instantiates `picardComponentNaturality` with the
geometric topologies of the two presentations. Its first conclusion is the
relabelling clause of the statement.

## The arithmetic action

For the second clause, `cameralArithmetic` descends the field action and
constructs the action on cocharacters. Conjugating inertia supplies
simultaneous compatibility of the field action and the weight map. The full
generic orbit and `cameralLoopAction` then yield the homomorphism on generic
points and a lift to loops. Bijectivity of these maps makes the lift an
automorphism of the loops of the first group.

Use these maps and the descended base compatibility in the second conclusion
of `picardComponentNaturality`. This gives the automorphisms of both component
groups with the claimed cocharacter, centre and geometric compatibility
formulas.

## Extension through the quotient by inertia

The map from cocharacters to the first component group is surjective, since
projection to coinvariants is surjective and the given identification is an
isomorphism. It kills inertia differences by the defining relation of the
coinvariants. Thus `picardComponentAction` applies when density and local
constancy hold, giving the extended actions and the character tests.
