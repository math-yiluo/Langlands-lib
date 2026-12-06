# Existence of the Jacquet–Langlands transfer from the split group

`Langlands.JacquetLanglands.squareIntegrableTransferExistence` proves
`SquareIntegrableTransferExistenceStatement.{u, uV, uW}` with all three universes free.
For a characteristic-zero nonarchimedean local field `F` and a central division algebra `D`
with its `F`-module topology and dimension `n²`, every irreducible smooth representation `A`
of `GL_n(F)` square-integrable modulo the centre with unitary central character has a
Jacquet–Langlands partner `B` on `Dˣ`. Their character values on matching regular pairs
satisfy `Θ_A(g) = (-1)^(n-1) Θ_B(g')`.

The proof applies `squareIntegrableTransferExistence_of_splitCoefficients` to
`BaseChange.ellipticOrbitalCoefficient`, `BaseChange.ellipticCoefficientTrace`, and
`unitaryDivisionTransferExistence`. The reduction combines the two split coefficient
identities in the normalized elliptic Weyl pairing and transfers orthogonality to
`Dˣ / Z(Dˣ)`. Completeness at the scalar character of `A` gives an irreducible admissible
`B` whose character has nonzero pairing with the transported character of `A`.
Inverse transfer gives a split partner `A'` of `B`. Scalar covariance at a matching pair
with nonzero character value gives `A'` the same unitary central character as `A`.
Its essential square-integrability then gives square-integrability. The nonzero pairing
and orthogonality show that `A'` is equivalent to `A`, so the pair with `B` transports to `A`.
[Forward reduction](SquareIntegrableTransferReduction.md)

This is the surjectivity argument for `Dˣ` in Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques* (1984), §B.1.g–h,
printed pp. 81–82, in the unitary central character scope of the Lean statement.
The split orthogonality input comes from Clozel, *Invariant harmonic analysis on the
Schwartz space of a reductive p-adic group* (1991), §3, printed pp. 106–111.
