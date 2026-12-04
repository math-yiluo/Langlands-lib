# Proof of the automorphism-equivariant family of Moy–Prasad isomorphisms

`Langlands.Geometry.Building.moyPrasadEquivariantFamily` proves
`MoyPrasadEquivariantFamilyStatement.{u}` for arbitrary `u`. It uses the
existence, equivariance and lift transport premises of that statement
for the supplied parahoric building and depth models. The module imports
only `Langlands.Geometry.Building.KPMoyPrasadEquivariantFamily`.

## Choice of the family

The proof splits on the depth range. In the weakly induced torus range
it uses `BaseMoyPrasadProductExistenceStatement` at each apartment point
to choose a base-field map with the required surjectivity and kernel.
Specializing the specification to `P.unramifiedApartmentLift` gives
`P.IsBaseMoyPrasadProductHom` for each chosen map. In the integer-shift
range the base-field clause of `MoyPrasadCongruenceExistenceStatement`
makes the corresponding choice and supplies
`P.IsBaseMoyPrasadCongruenceHom` directly.

## Comparison with the maximal unramified extension

In each range the base-field specification gives, in the chosen lift, a
homomorphism over the maximal unramified extension and its compatibility
square with the base-field map. Two private lemmas over arbitrary
`MaximalUnramified.BuildingData` show that this homomorphism is
surjective with the depth-\(s\) kernel:

- `isMoyPrasadQuotientHom_of_product` takes
  `UnramifiedMoyPrasadProductExistenceStatement`. That statement gives a
  surjective product homomorphism with the depth-\(s\) kernel, and any
  product homomorphism equals it.
- `isMoyPrasadQuotientHom_of_congruence` does the same with the
  unramified clause of `MoyPrasadCongruenceExistenceStatement` for
  congruence homomorphisms.

The private lemma `hasUnramifiedMoyPrasadComparison_of` packages the
lattice equalities at every depth, the homomorphism, its quotient
properties and its compatibility square into
`P.HasUnramifiedMoyPrasadComparison`. The lattice equalities come from
the base-field existence premise.

The homomorphism obtained from the specification is a map on the same
lifted depth-\(r\) group as the homomorphism expected by the comparison
structure. The two types differ only in the proof terms inside the
base-changed group scheme. These proofs are definitionally equal by proof
irrelevance. The proof applies the packaging lemma at reducible
transparency (`with_reducible`), so the elaborator compares the two types
without unfolding the base-changed group. At default transparency the
comparison unfolds that group into its pullback construction and does
not finish in practice. The kernel accepts the resulting term.

## Equivariance

For any rational automorphism and pair of points with
`P.AutomorphismMapsPoint`, the corresponding base-field equivariance
premise takes the lift transport premise and the specifications of the
two chosen maps. It returns `P.MoyPrasadEquivariantAt`, giving both depth
identifications and the square for the same family.

## Source

The product and integer-shift constructions come from the proof of
Theorem 13.5.1 in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), §13.5, printed pp. 474–476 (PDF pp. 505–507). This proof assembles
part (2) from the named premises for those constructions. The retained
book is `kaletha-prasad-2023-bruhat-tits-new-approach` with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
