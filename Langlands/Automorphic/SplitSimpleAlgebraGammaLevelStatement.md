# Conductor bounds and fixed vectors from the gamma factor of one coefficient

`Langlands.Automorphic.DivisionHeckeClass.SplitSimpleAlgebraGammaLevelStatement` is a
proposition about a finite extension `F` of `ℚ_p` with its local-field topology, residue
cardinality `q`, and normalized absolute value. It uses a central simple algebra `B` over `F`
of dimension `n²` with a splitting `B ≃ₐ[F] Matrix (Fin n) (Fin n) F`. The topology on `B` is
the module topology and its measurable space is Borel. The topology on `Bˣ` is the units
topology. Fix a nontrivial unitary additive character `ψ` of `F`.

The quantified data consist of an irreducible admissible complex representation `π` of `Bˣ`,
a nonzero function `f : B → ℂ` vanishing off the units, an additive Haar measure on `B`,
and a nonzero rational function `gam` of `X = q^(-s)`. The restriction of `f` to the units
lies in `biSmoothMatrixCoefficients π`, the span of coefficients formed with smooth vectors
and smooth linear functionals. The hypothesis on `gam` is `IsSimpleGammaFactor` with the
singleton `{f}` and the chosen measure.

- There is one integer `c` with `c ≤ orderAtZero gam` for all these data.
- For each integer `N` there is one open subgroup `U` of `Bˣ` such that every `π` in these
  data with `orderAtZero gam ≤ N` has a nonzero `U`-fixed vector.

## Mathematical origin

Godement–Jacquet's functional equation identifies the multiplier for one nonzero coefficient.
A compact-open test supported where the coefficient is constant and nonzero and the
determinant valuation is constant gives a nonzero zeta value. The functional equation for
that test determines `gam` by cancellation. Rescaling the additive Haar measure multiplies
the multiplier by a nonzero constant, leaving its order unchanged.

For a character `ψ⁰` of conductor `𝒪_F`, write `ψ(x) = ψ⁰(bx)` and let `a(π)` be the
exponent in the epsilon factor for `ψ⁰`. The gamma factor has order
`a(π) + n ord_F(b) + deg P_{π̃}`, where `P_{π̃}(q^(-s)) = L(s, π̃)⁻¹`. The polynomial for `π`
has constant term one, and reflection sends a polynomial of degree `d` to a rational function
of order `-d`. The character change contributes `n ord_F(b)`.

For general irreducible admissible `π`, embed it into a normalized parabolic induction from
supercuspidal representations `ρ_i`. The gamma factors of `π` and the induction `J` agree by
the subquotient calculation in Godement–Jacquet, printed p. 34. Multiplicativity and the
subquotient polynomial ratio on the dual side give
`a(π) = ∑_i a(ρ_i) + deg (L(s, π̃) / L(s, J̃))`, with the degree taken in `X`. Each `ρ_i` is
generic. The newform theorem gives `a(ρ_i) ≥ 0` and a nonzero vector at its newform level.
At each positive principal congruence level at least `a(π)`, the Levi therefore has a nonzero
fixed vector in its tensor product of the `ρ_i`. The principal congruence subgroup has an
Iwahori factorization for the block parabolic, so Casselman's fixed-vector lifting gives a
nonzero fixed vector in `π` at that level.

Thus `c = n ord_F(b)` is a lower bound. For the upper-bound clause it suffices to transport
the principal congruence subgroup at level `max(1, N − c)` to `Bˣ`.

## Sources

- R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, LNM 260, 1972.
  `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568`. Theorem 3.3 and (3.3.5),
  printed pp. 30–33, the subquotient calculation, printed p. 34, and Theorem 3.4, printed p.
  36.
- P. Deligne, D. Kazhdan and M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, 1984. `bdkv-1984-representations-local-field`, SHA-256
  `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3`. B.1.d–e, printed pp.
  79–80.
- H. Jacquet, I. I. Piatetski-Shapiro and J. Shalika, *Conducteur des représentations du groupe
  linéaire*, 1981. `jpss-1981-conductor`, SHA-256
  `986b06d6c16221fd55f04480604a1b17bf11004a704ab16b78acdd131ae6d49d`. Sections 1.1 and 5.1,
  printed pp. 199 and 211.
- H. Jacquet, *A correction to Conducteur des représentations du groupe linéaire*, 2012.
  `jacquet-2012-conductor-correction`, SHA-256
  `98f02c2aef04bff162c1ceb0a42dd122da746d1304a90d82366a848f22713adf`. Theorem 1, printed p.
  517, for essential-vector existence.
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  1977. `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`. Sections 3.5 and 4.4,
  printed pp. 452 and 454.
- W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, draft of 1 May 1995. `casselman-1995-admissible-representations`, SHA-256
  `78b921fc6331ad2b75389f37d15bd5ac3399e6cfc2d7555e1a4d666e0d42612a`. Proposition 3.3.6 and
  Theorem 5.1.2, printed pp. 36 and 46.
