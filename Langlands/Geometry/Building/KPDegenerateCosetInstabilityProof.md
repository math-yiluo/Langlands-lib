# Degenerate Moy–Prasad Lie cosets are geometrically unstable

`degenerateLieCosetIsUnstable` proves
`DegenerateLieCosetIsUnstableStatement`, the instability assertion of
Kaletha and Prasad, Proposition 13.6.7, under the local-field, model and
apartment hypotheses of the statement. For any real \(r\), the proof
multiplies the representative and the nilpotent element in its coset by
the same uniformizer power \(\pi^{\lceil-r\rceil_+}\). Periodicity puts
both in the lattice at the resulting nonnegative depth and places their
difference in the strict lattice there.

`parahoricContractionInApartment` supplies an apartment cocharacter
that contracts a conjugate of the shifted nilpotent element.
`exists_moyPrasadModelCocharacter` extends that cocharacter to the
depth-zero model. Conjugating it by the inverse of the integral
parahoric point gives an integral cocharacter whose generic fibre
contracts the shifted nilpotent element itself. Injectivity of the
generic Lie map forces all nonpositive integral weight coefficients to
vanish.

Equivariant reduction and projection give an orbit curve for the
descended reductive quotient over the Laurent polynomial algebra of the
algebraic closure of the residue field. Its positive exponents allow
extension to a polynomial curve through zero. The dense Laurent open
maps into the orbit, so zero lies in the Zariski closure of that orbit.
`moyPrasadGradedLieCoordinates` identifies the projected reductions of
the two shifted elements because their difference lies in the strict
lattice.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*
  (2023), Definition 13.6.5 and Proposition 13.6.7, second assertion,
  printed pp. 480–481, PDF pp. 511–512.
  Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`.
  SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
- Kaletha and Prasad, *Corrections and additions*, 1 November 2024,
  p. 49, updates the root-system reference at the end of §13.6.2.
  Literature ID `kaletha-prasad-2024-corrections`.
  SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
