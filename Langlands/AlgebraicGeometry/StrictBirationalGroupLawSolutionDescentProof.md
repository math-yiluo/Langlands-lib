# Descent of solutions of strict birational group laws over DVRs

The theorem `Langlands.AlgebraicGeometry.strictBirationalGroupLawSolutionDescent`
proves the proposition `Langlands.AlgebraicGeometry.StrictBirationalGroupLawSolutionDescentStatement`.
Given the existence of solutions over strictly Henselian DVRs, it
gives existence over each DVR, on the specified strict domain.

Pass to a faithfully flat strictly Henselian DVR extension with
separable extension of fraction fields. The solution over this
extension has a canonical group descent datum by uniqueness of
solutions and compatibility on triple overlaps. The solution's
fibre-dense open comes with an effective comparison to an open
on the original scheme. A fibre-dense affine open inside this
comparison gives an invariant reduced effective Cartier complement.
Its generic formation uses separability, and schematic closure
gives the equality of the two pulled-back ideals.

The divisor line bundle is equivariant and ample. For ampleness,
choose symmetric translations taking a given point into its affine
complement. The symmetric power identity is first proved over
fields by the cube comparison on pairs of proper curves and norm
descent from an algebraic closure. At a generic parameter this
gives a torsion class of the family. Comparing vertical Cartier
divisors carries the relation from the generic fibre to the DVR.
On each open integral component, use a section from strict Hensel
lifting if it meets the closed fibre, and the field identity if it
lies over the generic point. A common positive exponent then gives
actual section products of the original bundle with affine generation
opens.

Effective descent with the equivariant ample line bundle gives
an actual group scheme and its descended strict-domain open.
The open comparison and the group operations give the solution of
the original law.

The target is Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
§6.5, Corollary 2, printed pp. 157–158 (PDF pp. 164–165).
The source ID is `bosch-lutkebohmert-raynaud-1990-neron-models`, and
the file SHA-256 is
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.

- Uniqueness uses §5.1, Proposition 3, stated on p. 113 and proved
  on pp. 113–114 (PDF pp. 120–121).
- For effectivity, §6.1, Theorem 6(a) is stated on p. 135 and
  proved on p. 136 (PDF pp. 142–143). Theorem 6(b) is on p. 136
  (PDF p. 143).
- The square argument uses §6.3, Theorem 1, pp. 149–152 (PDF
  pp. 156–159), and the vertical argument in Lemma 2, pp. 150–151
  (PDF pp. 157–158). The field norm step follows Raynaud,
  *Faisceaux amples sur les schémas en groupes et les espaces
  homogènes*, LNM 119 (1970), Chapter IV, Theorem 2.6, pp. 65–66
  (PDF pp. 69–70 of Chapter IV).
- The ample Cartier complement construction is §6.4, Proposition 2,
  pp. 153–154 (PDF pp. 160–161).
- The invariant generic divisor and its schematic closure use
  the proof of §6.5, Theorem 1 under condition (a), p. 160
  (PDF p. 167).
