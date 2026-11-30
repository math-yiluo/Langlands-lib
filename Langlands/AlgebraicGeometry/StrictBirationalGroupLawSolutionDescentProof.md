# Descent of solutions of strict birational group laws over DVRs

## Statement

The theorem `Langlands.AlgebraicGeometry.strictBirationalGroupLawSolutionDescent`
proves the proposition
`Langlands.AlgebraicGeometry.StrictBirationalGroupLawSolutionDescentStatement`, the
implication

`StrictBirationalGroupLawHenselianSolutionStatement.{u} → StrictBirationalGroupLawSolutionStatement.{u}`.

Suppose that over every Henselian discrete valuation ring with separably
closed residue field, every birational group law on a smooth, separated,
surjective, quasi-compact scheme locally of finite type, strict on a
fibre-dense open `X'`, has a solution with domain `X'`. Then the same holds
over every discrete valuation ring.

## Proof

The proof applies the reduction
`strictBirationalGroupLawSolutionDescent_of_cartierComplementAmple` of
`StrictBirationalGroupLawCartierDescentReduction` to the ampleness theorem
`Langlands.GroupScheme.Descent.dvrCartierComplementAmple` of
`DvrCartierComplementAmpleProof`.

The reduction passes to a faithfully flat strictly Henselian DVR extension
with separable extension of fraction fields. The solution over this
extension has a canonical group descent datum, by uniqueness of solutions
and compatibility on triple overlaps. The image of its solution embedding
is a fibre-dense open with a cartesian quotient over the original base.
It contains a fibre-dense affine open `V` with a cartesian quotient, in
particular invariant under the Čech relation. There is an effective Cartier
divisor with support the complement of `V` whose ideal has equal pullbacks
along the two arrows of the relation. It is constructed as the reduced
closed subscheme on the complement. Separability makes its pullbacks to the
generic fibre reduced, and schematic closure carries the equality of the two
pulled-back ideals from the generic fibre to the whole group.

The divisor line bundle is equivariant. Its ampleness is the ampleness
theorem. To prove that theorem, for each point choose a section `a` with
values in an affine open neighbourhood of the unit section with
geometrically integral fibres, such that right translation by `a` and its
inverse take the point into `V`. Let `t` be right translation by `a` and
`L` the divisor line bundle. Then for some `n > 0` there is an isomorphism
`(t^* L)^{⊗n} ⊗ ((t⁻¹)^* L)^{⊗n} ≅ L^{⊗(n+n)}`. This power identity is
first proved over fields. There it uses the cube comparison on opens of
pairs of smooth proper curves, and the norm descent of tensor-power
isomorphisms from an algebraic closure. At a generic parameter this gives a
torsion value of the family class. Comparing vertical Cartier divisors
carries the relation from the generic fibre to the DVR. On each open
integral component of the group, use a section from strict Hensel lifting
if the component meets the closed fibre, and the field identity if it lies
over the generic point. A common positive exponent then gives the power
identity on the whole group. Translates of the canonical section of the
divisor then give sections of powers of `L` whose non-vanishing opens are
affine and cover the group.

Effective descent with the equivariant ample line bundle gives a group
scheme over the original DVR and its descended strict-domain open. The
open comparison and the group operations give the solution of the
original law.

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
