# The idelic Hilbert pairing and the Artin action on radicals

`ideleHilbertPairing_principalIdele_eq_kummerCharacter` compares the arithmetic
Hilbert pairing of an idèle \(a\) and a principal idèle \(b\) with the geometric
global Artin symbol of \(a\). Over a number field \(K\) containing a primitive
\(n\)-th root of unity, take a radical \(\beta^n=b\) in a finite abelian extension
\(L/K\). The pairing equals the Kummer character \(\sigma\mapsto\sigma(\beta)/\beta\)
evaluated at the inverse global Artin symbol of \(a\).

The local comparisons extend the arguments in `NumberFieldHilbertProductProof`
to arbitrary completed units in the first slot. At a finite place, one computes
the Hilbert norm-residue symbol in the localized extension. The decomposition
group equivalence identifies the local Artin action with the action on the
global radical. The inverse comes from the arithmetic Hilbert-symbol convention
and the geometric Artin convention. At a real place, the quadratic symbol
agrees with the action of complex conjugation when the first argument and the
square of the radical are both negative. The complex-place symbol and Artin
factor are trivial. The proof multiplies the local comparisons over the
finitely many contributing places and applies `character_product` from
`Langlands.ClassFieldTheory.Global.Artin.CharacterProduct` to the Kummer
character composed with inversion.
