# Generic nonzero intertwiners from the opposite to the standard induction

Module `Langlands.Covering.KazhdanPatterson.KPOppositeGenericIntertwinerProof`.

## Result

**`kpOppositeGenericIntertwiner : KPOppositeGenericIntertwinerStatement.{u}`** proves the
statement `Langlands.KazhdanPatterson.KPOppositeGenericIntertwinerStatement` of
`Langlands.Covering.KazhdanPatterson.KPOppositeFamilyInputStatements`.

Let `F` be a nonarchimedean local field and `σ` a central two-cocycle on `GL_r(F)` with values in
`μ_n(F)`. Let `D` be a local splitting (the cover carries `D.topology`), assume `n ≠ 0` in `F`,
and let `ε` be a faithful coefficient character. Let `B` be a block shape with `k` blocks, `τ`
an irreducible genuine representation of the covered Levi of `B`, and `a : Fin k → ℤ`
injective. For `s ∈ ℝ` let `τ_s` be the twist of `τ` by `∏ᵢ |det xᵢ|^{s aᵢ}`. Let `X_s` and
`Y_s` be its normalized inductions from the opposite and the standard parabolic of `B`. Then
for all but finitely many `s` some intertwiner `X_s → Y_s` is nonzero on some vector.

This is the generic part of Kaplan–Lapid–Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local field*
(Represent. Theory 27, 2023), Proposition 5.2(5) and its proof (p. 1069). That proof says the
statement is proved as in Bernstein–Deligne–Kazhdan, *Trace Paley–Wiener theorem for reductive
p-adic groups* (1986), Lemma 5.4(iii), whose proof separates generically the central characters
of associated Levi subgroups. The Lean proof carries out this central-character comparison
explicitly for the one-parameter family. It uses the geometric-lemma filtration of
Bernstein–Zelevinsky (Ann. Sci. ÉNS 10 (1977), §2.12) in the form for covers of Kaplan–Szpruch
(2023), §3.

## Proof

1. Write `B = kpRootShape r J` (`BlockShape.leviRootSubsetEquiv` is an equivalence). Let
   `I = leviRootSubsetEquiv r B.reverse`, so that `kpRootShape r I = B.reverse`. Let `w` lift
   the block-reversal matrix `B.reverseMatrix F`. Then `x ↦ w x w⁻¹` maps `M̃_I` onto `M̃_J`
   (`kpLevi_reversal_conjugation`).
2. By `kpOppositeLevi_genericHom` (module `KPOppositeGenericCore`), outside a finite set of `s`
   there is an intertwiner `f : r^G_J (i^G_I (ʷ⁻¹τ_s)) → τ_s` with `f v ≠ 0` for some `v`. Fix
   `s` outside it.
3. `kpOppositeJacquetLeviIso` (module `KPOppositeJacquetLeviTransport`) is an isomorphism
   `Φ : r_B(X_s) ≅ r^G_J (i^G_I (ʷ⁻¹τ_s))`. Then `g = f ∘ Φ` is an intertwiner
   `r_B(X_s) → τ_s` with `g(Φ⁻¹ v) = f v ≠ 0`.
4. Frobenius reciprocity for the standard parabolic, `kpNormalizedFrobenius`, is a linear
   equivalence `Hom(X_s, Y_s) ≃ Hom(r_B(X_s), τ_s)`. The preimage of `g` is a nonzero intertwiner
   `X_s → Y_s`, hence nonzero on some vector.

So the set of `s` for which no intertwiner `X_s → Y_s` is nonzero on a vector lies in the finite
exceptional set of step 2.

## Supporting modules

- `Langlands.Representation.Filtration.CentralPolynomialGradedMap`: separating a graded piece by a
  polynomial in a central element.
- `Langlands.Covering.KazhdanPatterson.KPLeviJacquetCentralPolynomials`: annihilating polynomials
  through `kpLeviInduction`, through Jacquet modules of twists, and on Jacquet modules of
  irreducible representations.
- `Langlands.Covering.KazhdanPatterson.KPTorusRealPowerCharacter`: the real-power character on
  lifted diagonal elements, the sum-of-squares inequality, and uniqueness of the open-cell
  representative.
- `Langlands.Covering.KazhdanPatterson.KPOppositeJacquetLeviTransport` and
  `Langlands.Covering.KazhdanPatterson.KPOppositeGenericCore`, described above.

The route differs from the open-cell argument sketched in the Markdown of
`KPOppositeFamilyInputStatements`. No embedding of `τ_s` into `r_B(X_s)` is used. The nonzero
map `r_B(X_s) → τ_s` comes directly from the geometric-lemma filtration: a polynomial in the
central element separates the open-cell piece, which is isomorphic to `τ_s`.
