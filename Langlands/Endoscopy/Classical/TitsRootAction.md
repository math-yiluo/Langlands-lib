# Signed action on the absolute lattice

`Langlands.Endoscopy.ClassicalTits.RootActionStatement` records the lattice facts
used in transporting the sets in the Langlands–Shelstad formula. The coordinates
are those of `TitsMatrix`, from AGIKMS, Appendix A.3, pp. 140–142. The facts here
are elementary consequences of the coordinate descriptions.

For a signed permutation $w=(p,f)$ of $n$ coordinates, `Signed.inverse` has
permutation $p^{-1}$ and sign bit $f(p^{-1}(i))$ at $i$. The statement asserts
that `Signed.act` sends the identity to the identity, acts by composition in
function order, and has the action of this inverse as a two-sided inverse.
It is bijective and preserves the integral dot product. These clauses have no
restriction on signs. In particular they apply to the negative reversal used
for the action of Galois on a unitary torus.

Write $P$ for the positive absolute **coroots** of any of the four kinds.
The two finite sets $P$ and $-P$ are disjoint. For a valid action, its inverse
and its composite with any other valid action are valid, and it sends every
member of $P\cup(-P)$ into that union. Validity rules out sign changes in
type A. In type D it allows the outer involution, as needed for AGIKMS §1.7,
p. 24. The sign test is on the whole absolute system, including coroots
whose restriction to the split center of a Levi is zero.
