# Elliptic character constancy from square-integrable transfer

`ellipticCharacterNearOneFromTransfer` proves the implication
`EllipticCharacterNearOneFromTransferStatement`. Its premise is
`SquareIntegrableTransferExistenceStatement`, specialized to a division-side
representation with carrier in `Type 0`. Its conclusion is
`EllipticCharacterNearOneStatement` at both of its universe parameters.

For `n > 0`, the proof chooses the central simple algebra of degree `n` and
Brauer invariant `1/n` in `ℚ/ℤ` using `csaOfInvariant`. The invariant has additive
order `n` by `denominatorEquiv` and the order of `1` in `ZMod n`. The equality of
the Brauer period and the reduced degree equips the algebra with a division ring
structure by `divisionRingOfOrderEqReducedDegree`. Give it its module topology over
`F`.

For an irreducible essentially square-integrable `π`, the definition supplies a
square-integrable real determinant-power twist `π₀`. Twisting preserves
irreducibility. Apply the transfer premise to the smooth representation associated
to `π₀` and the chosen division algebra. `characterNearOneFromPair` gives a common
nonzero character value on the regular elliptic elements in a neighborhood of `1`.
Intersect that neighborhood with the open kernel of the determinant norm.
The actions of `π₀` and `π` agree on this kernel, so their integrated operators
and traces agree on tests supported there. In the local character-value condition
at each point, the proof intersects the witnessing open set with this kernel and
uses equality of the action integrands. This gives the same character value for `π`.

In rank zero the characteristic polynomial is `1`, a unit. There are no regular
elliptic elements, so the statement holds with value `1` on the whole group.

Henniart–Lemaire use the near-identity character value in their positive-characteristic
base-change argument and point to Jacquet–Langlands as a way to obtain it.
(*Changement de base et induction automorphe pour GL_n en caractéristique non nulle*,
Mémoires de la Société Mathématique de France, nouvelle série, no. 124 (2011),
§II.6.1, printed p. 118, and §II.6.7, printed p. 123.)
The characteristic-zero transfer premise here is the direction from `GL_n(F)` to
`Dˣ` of the principal theorem of Deligne–Kazhdan–Vignéras, *Représentations des
algèbres centrales simples p-adiques* (1984), printed p. 34, restricted to
representations with unitary central character.
