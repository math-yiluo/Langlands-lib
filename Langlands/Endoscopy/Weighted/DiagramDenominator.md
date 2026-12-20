# Signed denominators at diagram roots

This is a choice of preliminary denominators for the explicit factors
of Mœglin–Waldspurger I.2.2, pp. 32–33, with the unit condition of
I.6.3, p. 164. We use the characters at symmetric orbits described in
Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §3.4, p. 7.

Suppose the diagram has a regular group point. The sign involution on
a symmetric root field is nonidentity. Otherwise the identity would
reverse the root since it agrees with a reversal on that field. The
restriction of the root would vanish and the orbit norm would be the
zero character by evaluation on the fixed lattice. This contradicts
regularity.

For a finite splitting field with the spectral norm,
`DiagramRootChart.signedDenominator` takes a [difference of conjugates](RootSignUnit.md)
at a symmetric representative and $1$ at an asymmetric one. For a
normal splitting field embedded in the separable closure, this is a unit
unless the signs are conjugate under inertia, by the
[residue action criterion](DiagramSignResidue.md).

In characteristic zero and odd residue characteristic,
`NormCharacters.ramified_eq` identifies the ramified indices for
[the tame extensions](DiagramChi.md) with `inertiaIndices`, the set
of representatives whose signs are conjugate under inertia. In one
direction every fixed unit is a norm when the residue action is
nontrivial. In the other, an inertia reversal supplies a fixed unit
outside the norm image by lifting a nonsquare.
