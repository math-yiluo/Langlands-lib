# Local twist rigidity of witnessed relative pairs

`RelativeWitnessedTwistRigidityStatement` concerns a witnessed pair at a finite
place \(v\) of a number field \(F\), for a finite Galois extension and an
arithmetic fundamental class family. It assumes compactness of the additive
adèle quotient and a unitary Hecke character \(\Omega\). If the local component
of the pair's presentation is isomorphic to its determinant twist by
\(\Omega_v\), the Weil character defined by \(\Omega_v\) and geometric
reciprocity fixes the pair's local class in the continuous exact Grothendieck
group. The field, Weil-carrier and presentation universes are independent.

The implication uses the equality of pairings in Henniart (2000), §2.8,
printed pp. 447–448, together with the twist of associated pairs in §2.2.
`relativeWitnessedTwistRigidity` implements it as follows.

1. `WitnessedGenerator.exists_heckeTwist` constructs the second witnessed pair.
   The determinant-multiple theorems identify its association, and local
   transfer reciprocity identifies its Weil and automorphic lattice elements
   with the indicated twists of the original elements.
2. The local determinant-twist intertwiner transports the twisted unitary
   supercuspidal support to the original irreducible local component.
   Supercuspidal support uniqueness gives equality of the two automorphic
   lattice elements.
3. `relativeCertifiedPoleComparisons` supplies the comparisons for the
   standard finite additive character. The resulting `relativePolePairing`
   isometry is injective and sends each witnessed Weil element to its
   automorphic element. Thus the Weil elements agree. Exact realization
   commutes with the unitary twist and identifies the original element with
   the local class, which proves the asserted equality.

G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
un corps p-adique*, Invent. Math. 139 (2000), 439–455, §§2.2 and 2.8,
registered as `henniart-2000-simple-proof`.
