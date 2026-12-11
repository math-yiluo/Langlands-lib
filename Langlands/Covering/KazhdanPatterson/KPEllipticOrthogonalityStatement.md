# Elliptic orthogonality on the Kazhdan–Patterson covers

The module `Langlands.Covering.KazhdanPatterson.KPEllipticOrthogonalityStatement` states
`KPEllipticOrthogonalityStatement`, the orthogonality relations for the characters of irreducible
genuine square-integrable representations of the Kazhdan–Patterson cover `G̃` of `GL_r(F)` with
respect to the elliptic inner product. Y. Z. Flicker and D. A. Kazhdan, *Metaplectic
correspondence*, Publ. Math. IHÉS 64 (1986), 53–110, define this inner product in §24
(pp. 93–94). They use the relations `⟨χ, χ'⟩ = 1` or `0` for square-integrable representations
of `G̃` in the proofs of Proposition 25 (p. 94), of the Proposition of §27 (p. 98) and on p. 109, quoting Kazhdan's Theorem K (§25.1, p. 95). For covering groups, W.-W. Li, *La
formule des traces pour les revêtements de groupes réductifs connexes. II*, Ann. Sci. Éc. Norm.
Supér. (4) 45 (2012), Remarque 5.8.11 (p. 856), derives them from the simple local trace formula
for the cover, as Arthur does for reductive groups. The module does not prove the statement. Its
declaration is in the namespace `Langlands.KazhdanPatterson`.

## The data

- `F` is a nonarchimedean local field (`IsNonarchimedeanLocalField F`) of characteristic zero
  (`CharZero F`), as in Li §§4–5 (p. 790) and in Kazhdan's Theorem K. `n` is positive
  (`NeZero n`), `F` contains a primitive `n`-th root of unity (`hζ`), `n` is nonzero in `F`
  (`hn`), and `hA` records that every element of `μ_n(F)` has order dividing `n`.
- `H` is the Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse; `r` is
  positive and `c` is an integer, the twisting parameter.
- `hc` says that the kernel of the projection `typeASteinbergProjection r F` from the Steinberg
  group to `GL_r(F)` is central, and `ψ` is a coefficient map on that kernel taking the value
  `H⁻¹ x y` on every Steinberg defect `typeASteinbergDefect α x y`.
- `G = (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)` is the factor
  set of the Kazhdan–Patterson cover with twist `c`, the same cover as in
  `KPKazhdanDensityStatement`. Its extension `G.Extension` is the cover `G̃` of `GL_r(F)` by
  `μ_n(F)`, with projection `projection G` and inclusion `inl G` of `μ_n(F)`.
- `D : LocalSplitData (projection G)` supplies the topology of `G̃`, making it a Hausdorff,
  locally compact, totally disconnected topological group.
- `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)` is an injective character of `μ_n(F)`.
- `μZ` is a Haar measure on `G̃ ⧸ Subgroup.center G̃` (Borel σ-algebra); it enters only through
  square-integrability, which does not depend on its normalization.
- `S` is a set of maximal tori of `GL_r(F)` containing exactly one torus from each
  `GL_r(F)`-conjugacy class (`BaseChange.WeylTorus.IsRepresentativeSet`).
- For `T ∈ S`, `T̃ = T.val.comap (projection G)` is the preimage of `T` in `G̃` (the local
  `lift T`), and `QT T = T̃ ⧸ (Subgroup.center G̃).subgroupOf T̃` is its quotient by the centre
  `Z̃` of `G̃` (the centre lies in `T̃`, because its image is central in `GL_r(F)` and the centre
  of `GL_r(F)` lies in every maximal torus). `νT T` is a Haar measure on `QT T` (Borel σ-algebra
  of the quotient topology).
- A torus `T` is elliptic (`IsElliptic T`) when it is the centralizer `BaseChange.glCentralizer g`
  of a regular elliptic element `g` (`JacquetLanglands.IsRegularElliptic`: regular semisimple
  with irreducible characteristic polynomial), the condition of the Library's
  `BaseChange.WeylTorus.IsElliptic`. Then `T ≅ E^×` for a field extension `E/F` of degree `r`,
  and `T̃ / Z̃` is compact.
- An element `t ∈ G̃` is good regular (`IsGoodRegular t`) when `projection G t` is regular
  semisimple and `t` is good (`IsGoodCoverElement (projection G) t`).
- `ρ` and `π` are representations of `G̃` on complex vector spaces `V`, `W` in `Type`. Both are
  irreducible, square integrable modulo the centre (`IsSquareIntegrableModCenter`: admissible,
  with a unitary central character, and with matrix coefficients in `L²(G̃/Z̃, μZ)`), and genuine
  (`ρ (inl G a) v = ε(a) • v`, and likewise for `π`). `cρ`, `cπ` are unitary central characters
  of `ρ`, `π` (`UnitaryCentralCharacter`) with `cρ.character = cπ.character`.
- `Θρ`, `Θπ : G̃ → ℂ` give the character values of `ρ`, `π` at every `g ∈ G̃` whose image
  `projection G g` is regular elliptic: `HasCharacterValue ρ hρ.1 g (Θρ g)`, and likewise for
  `π`. Such values exist by the local integrability of characters
  (`KPCharacterLocalIntegrabilityStatement`) and are unique (`HasCharacterValue.unique`).

## The statement

Under these hypotheses `KPEllipticOrthogonalityStatement` asserts:

1. **Finiteness.** The set of elliptic tori in `S` is finite.
2. **The integrands.** There are functions `p T : QT T → ℂ`, one for each elliptic `T ∈ S`, such
   that for every `t ∈ T̃`
   `p T (t Z̃) = |D(t)| / |W(T)| · Θρ(t) · conj Θπ(t)` if `t` is good regular, and `0` otherwise.
   Here `|D(t)| / |W(T)|` is `WeylTorus.integrationWeight T` at `projection G t`: the normalized
   absolute value of the Weyl discriminant divided by the order of the rational Weyl group
   `N(T)/T` of `T`.
3. **Integrability.** Each `p T` is integrable for `νT T`.
4. **Orthogonality.**
   `∑_{T ∈ S elliptic} (νT T)(QT T)⁻¹ ∫ p T dνT T = 1` if `ρ` and `π` are equivalent
   (`Nonempty (ρ.Equiv π)`) and `0` otherwise.

The left side of 4 is Flicker and Kazhdan's inner product
`⟨χ_ρ, χ_π⟩ = ∑_T [W(T)]⁻¹ |T̃/Z̃|⁻¹ ∫_{T̃/Z̃} Δ(t)² χ_ρ(t) conj χ_π(t) dt` (§24, p. 93), with
`Δ(t)² = |D(t)|`: dividing by the total mass of `νT T` is their normalization `|T̃/Z̃|⁻¹`, and it
makes the left side independent of the choice of the Haar measures `νT T`. It is linear in the
first character and conjugate linear in the second.

## Why the integrands exist

The function `t ↦ |D(t)| / |W(T)| · Θρ(t) · conj Θπ(t)` (set to `0` off the good regular
elements) is invariant under translation by `Z̃`, so it descends to `QT T`:

- For `z ∈ Z̃`, `t` is good regular if and only if `z t` is, because `projection G z` is a scalar
  matrix and `z` is central in `G̃`; and `D(z t) = D(t)`, since the adjoint action of a scalar
  matrix is trivial.
- At a good regular `t` of an elliptic torus, `projection G t` is a regular semisimple element of
  `T ≅ E^×` and so generates `E`; its characteristic polynomial is irreducible, so
  `projection G t` is regular elliptic and `Θρ(t)`, `Θπ(t)` are character values. Translating a
  test function by the central element `z` multiplies the distribution character of `ρ` by
  `ω(z)`, where `ω = cρ.character = cπ.character`, so `Θρ(z t) = ω(z) Θρ(t)` and
  `Θπ(z t) = ω(z) Θπ(t)`, and `|ω(z)| = 1`.

At a regular elliptic `t` that is not good there is `x ∈ G̃` with `x⁻¹ t x = inl G a * t` for some
`a ≠ 1`, so that `Θρ(t) = ε(a) Θρ(t)` and `Θρ(t) = 0` because `ε` is injective; setting the
integrand to `0` there agrees with the character values.

Integrability (3) follows from the local boundedness of `|D|^{1/2} Θ` (Li, Théorème 4.3.2 and
Corollaire 4.3.3, pp. 820–821, recorded in `KPCharacterLocalIntegrabilityStatement`) on the compact quotient `T̃ / Z̃`.

## Proof in the sources

For `GL_r(F)` the relations are Kazhdan's (*Cuspidal geometry of p-adic groups*, J. Analyse
Math. 47 (1986), Theorem K) and Clozel's (Theorem 3 of *Invariant harmonic analysis on the
Schwartz space of a reductive p-adic group*, 1991; the Library states them as
`BaseChange.EllipticCharacterOrthogonalityStatement`). Li's Remarque 5.8.11 (p. 856) states that
the proof for covers is the same as Arthur's (*A local trace formula*, §6), with the tempered
invariant Paley–Wiener theorem for the cover (Li, Théorème 5.6.10) in place of its `K̃`-finite
compactly supported version: one compares the simple local trace formula for the cover with
pseudo-coefficients of `ρ` and `π`, whose orbital integrals at the elliptic good elements are
the conjugate characters, through the Weyl integration formula on `G̃`
(`KPWeylIntegrationFormulaStatement`). Elements of `T̃` that are not good do not contribute,
because genuine characters vanish there.

## Notes on the formulation

- **Torus form.** The statement keeps Flicker and Kazhdan's sum over elliptic tori with explicit
  Weyl-group and discriminant weights, which is the form in which the inner product meets the
  Weyl integration formula and the character relations of their §24, rather than the
  common-measure form of `BaseChange.EllipticCharacterOrthogonalityStatement`.
- **Central characters.** The hypothesis `cρ.character = cπ.character` is the condition of
  Flicker and Kazhdan that the functions transform on `Z̃` by the same character; without it the
  integrand does not descend to `T̃ / Z̃`. Genuineness of `π` follows from that of `ρ` and this
  hypothesis, since `inl G` maps `μ_n(F)` into the centre; both are stated.
- **Character values.** `Θρ`, `Θπ` are arbitrary functions on `G̃` constrained only at the elements
  over regular elliptic elements, where they are the character values; their values elsewhere do
  not enter the statement.
- **The cover.** The cover is fixed by `H`, `ψ`, `c` and `D` as in the other local statements of
  the Kazhdan–Patterson modules.
