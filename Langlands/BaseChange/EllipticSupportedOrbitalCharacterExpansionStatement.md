# Elliptic orbital integrals of elliptically supported test functions as character sums

Lean module: `Langlands.BaseChange.EllipticSupportedOrbitalCharacterExpansionStatement`
(namespace `Langlands.BaseChange`). The file states the proposition
`EllipticSupportedOrbitalCharacterExpansionStatement.{u, uV}` and does not prove it.

## The statement

```lean
def EllipticSupportedOrbitalCharacterExpansionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ), 0 < n →
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI := centralQuotientMeasurableSpace F n
    ∀ χ : Subgroup.center (GeneralLinear n F) →* ℂˣ, (∀ z, ‖(χ z : ℂ)‖ = 1) →
    ∀ (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
      (μ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))) [μ.IsHaarMeasure]
      (h : SchwartzBruhat (GeneralLinear n F)),
      Function.support h ⊆ {g | IsRegularElliptic g} →
      ∃ (k : ℕ) (V : Fin k → Type uV) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module ℂ (V i))
        (ρ : ∀ i, Representation ℂ (GeneralLinear n F) (V i))
        (hρ : ∀ i, IsSquareIntegrable (ρ i)) (a : Fin k → ℂ),
        (∀ i, (ρ i).IsIrreducible) ∧ (∀ i, HasCentralCharacterRep (ρ i) χ) ∧
        ∀ γ : GeneralLinear n F, IsRegularElliptic γ →
          ∀ θ : Fin k → ℂ, (∀ i, HasCharacterValue (ρ i) (hρ i).isAdmissible γ (θ i)) →
            ∫ q, (∫ z, (χ z : ℂ) * h (z.val * (Quotient.out q * γ * (Quotient.out q)⁻¹)) ∂μZ) ∂μ =
              ∑ i, a i * star (θ i)
```

In words: let `F : Type u` be a nonarchimedean local field of characteristic zero and `0 < n`.
Let `G = GL_n(F)` (`GeneralLinear n F`) carry the topology of the module
`Langlands.Group.GL.LocalFieldTopology`, which is Hausdorff, locally compact and totally
disconnected, and its Borel σ-algebra. Let `Z` be the centre of `G` (`Subgroup.center`, the
scalar matrices), with the subspace topology and the induced σ-algebra, and give `G ⧸ Z` its
Borel σ-algebra `centralQuotientMeasurableSpace`. Take

- a character `χ : Z →* ℂˣ` with `‖χ z‖ = 1` for every `z` (a unitary character),
- a Haar measure `μZ` on `Z` and a Haar measure `μ` on `G ⧸ Z`,
- `h ∈ C^∞_c(G)` (`SchwartzBruhat`, the locally constant compactly supported functions
  `G → ℂ`) whose support `{g | h g ≠ 0}` consists of regular elliptic elements
  (`IsRegularElliptic`: the characteristic polynomial is separable and irreducible over `F`).

Then there are `k : ℕ`, complex vector spaces `V_i : Type uV`, representations `ρ_i` of `G` on
`V_i` and complex numbers `a_i` (`i < k`) such that

- each `ρ_i` is irreducible (`Representation.IsIrreducible`) and square-integrable modulo the
  centre (`IsSquareIntegrable`, which includes admissibility and a unitary central character),
- each `ρ_i` has central character `χ` (`HasCentralCharacterRep`: `ρ_i(z) v = χ(z) v`),
- for every regular elliptic `γ` and all `θ_i` such that `θ_i` is a value of the character of
  `ρ_i` at `γ` (`HasCharacterValue`, with the admissibility given by `IsSquareIntegrable`),

  `Λ_h(γ) := ∫_{G/Z} ∫_Z χ(z) h(z · g_q γ g_q⁻¹) dμZ(z) dμ(q) = ∑_i a_i · conj θ_i`,

  where `g_q = Quotient.out q` and `conj θ_i` is `star (θ i)`.

The integrals are Bochner integrals. The `ρ_i` need not be pairwise non-isomorphic, and the
coefficients `a_i` are not specified; they do not depend on `γ`. For `k = 0` the conclusion
says that `Λ_h` vanishes at every regular elliptic element.

### Remarks on the formulation

- *The integrand does not depend on the representative.* If `g' = g z'` with `z' ∈ Z`, then
  `g' γ g'⁻¹ = g γ g⁻¹` because `z'` is central. So the inner integral depends only on the
  class `q = gZ`, and `Quotient.out q` only selects a representative of it.
- *The integrals converge.* Put `h^χ(x) = ∫_Z χ(z) h(z x) dμZ(z)`. For a continuous `χ` the
  function `z ↦ χ(z) h(z x)` is continuous with compact support, `h^χ` is locally constant,
  `h^χ(z₀ x) = χ(z₀)⁻¹ h^χ(x)` for `z₀ ∈ Z`, and `h^χ` vanishes off `Z · supp h`. For regular
  elliptic `γ` the conjugacy class of `γ` is closed and the centralizer of `γ` is compact
  modulo `Z`, so `q ↦ h^χ(g_q γ g_q⁻¹)` is a locally constant function with compact support on
  `G ⧸ Z`. Both integrals are thus integrals of continuous compactly supported functions.
- *Behaviour under the centre.* Replacing `γ` by `z₀ γ` with `z₀ ∈ Z` multiplies `Λ_h(γ)` by
  `χ(z₀)⁻¹ = conj χ(z₀)`, and multiplies the character value of each `ρ_i` by `χ(z₀)`, so the two
  sides transform in the same way.
- *Continuity of `χ`.* The statement does not require `χ` to be continuous. If a nonzero smooth
  representation has a central character, that character is trivial on `Z ∩ K` for a compact
  open subgroup `K` fixing a nonzero vector, hence continuous; so the `ρ_i` of the conclusion
  can exist with `k > 0` only for continuous `χ`, and the sources consider continuous characters
  only. For a discontinuous `χ` the statement holds with `k = 0`: wherever `z ↦ h(z x)` is not
  identically zero it is a nonzero constant on a nonempty open subset of `Z`, a homomorphism
  `Z → ℂˣ` that is Haar measurable on a nonempty open subset of `Z` is continuous, so
  `z ↦ χ(z) h(z x)` is then not almost everywhere strongly measurable, and the inner Bochner
  integral is `0` for every `x`.
- *Character values.* `HasCharacterValue ρ hρ γ θ` says that for every Haar measure on `G` the
  distribution character `Character.distribution` of `ρ` equals `θ` times that measure on the
  test functions supported in some neighbourhood of `γ`. Such a value is unique
  (`HasCharacterValue.unique`). By Harish-Chandra's theorem, near a regular semisimple element
  the character of an irreducible admissible representation is given by a locally constant
  function, so at a regular elliptic `γ` exactly one family `θ` satisfies the hypothesis.
- *The universe `uV`.* An irreducible smooth representation of `G` is admissible, so its space
  is a countable union of finite-dimensional spaces of fixed vectors under compact open
  subgroups and has countable dimension. It therefore has an isomorphic copy with carrier in
  any universe, and the hypotheses on the `ρ_i` are invariant under isomorphism
  (`isSquareIntegrable_iff_of_equiv`, `HasCentralCharacterRep.of_equiv`,
  `hasCharacterValue_iff_of_equivariant`). So the choice of `uV` does not change the
  mathematical content.

## Sources

Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour `GL_n` en
caractéristique non nulle*, Mémoires de la Société Mathématique de France, nouvelle série,
no. 124 (2011), DOI 10.24033/msmf.436; PDF page = printed page + 8. Take `E = F` and `σ = 1` throughout; by II.4.6 (printed p. 88) the σ-discrete
series of `G(E)` are then the usual discrete series of `G(F)`.

- II.2.6, printed p. 66: `C^∞_c(G(F), ω)` is the space of locally constant functions `f` on
  `G(F)`, compactly supported modulo the centre, with `f(zg) = ω⁻¹(z) f(g)` for `z` in the
  centre (for `E = F`). A Haar measure `dz` on the centre gives the surjection
  `f ↦ f_ω`, `f_ω(g) = ∫ ω(z) f(zg) dz`, from `C^∞_c(G(F))` onto `C^∞_c(G(F), ω)`.
- II.2.7, printed p. 67: for an admissible `π` with `π(zg) = ω(z) π(g)` and a Haar measure
  `dḡ` on the quotient by the centre, `Θ_π(f) = trace π(f dḡ)` for `f ∈ C^∞_c(G(F), ω)`, and
  `Θ_π(f_ω) = Θ_π(f)` for `f ∈ C^∞_c(G(F))` when `dḡ = dg / dz`.
- II.4.9, Proposition (orthogonalité des caractères pour les séries σ-discrètes), printed
  p. 92: the characters of the discrete series of `G` with central character `χ` form an
  orthogonal basis of the pre-Hilbert space of locally constant functions on the regular
  elliptic set that are invariant under conjugation, transform by `χ` under translation by the
  centre and have finite norm for the elliptic scalar product of formula (1), which for `E = F`
  is a sum over the elliptic maximal tori `T` of `|W_T(F)|⁻¹` times the integral over `T`
  modulo the centre of `|D_G| φ conj ψ`. Section II.4.9 works under the standing hypothesis
  that the theorem of II.4.6 holds; that theorem is proved in II.6.
- II.4.10, printed p. 93: a function in `C^∞_c(G(F))` or `C^∞_c(G(F), ω)` is *elliptic* if its
  orbital integrals vanish at the regular non-elliptic elements. For `γ` regular elliptic the
  centralizer of `γ` is compact modulo the centre, and the orbital integral is normalized as
  `Λ(f, γ) = ∫_{Z \ G} f(g⁻¹ γ g) dḡ`. Lemme 1: for a unitary character `ω` of the centre and an
  elliptic `f ∈ C^∞_c(G(F), ω)`, `Λ(f, γ) = ∑_π Θ_π(f) conj Θ_π(γ)` for every regular elliptic
  `γ`, where `π` runs over the classes of discrete series with central character `ω`.
  Remarque (1) derives Lemme 1 from Henniart–Lemaire 2006, *Intégrales orbitales tordues sur
  `GL(n, F)` et corps locaux proches: applications*, Canad. J. Math. 58, 4.7. Remarque (2):
  `conj Θ_π(γ) = Θ_π̌(γ)` for a unitary irreducible `π` and regular `γ`.

David Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986), 1–36; printed
page = PDF page. Kazhdan works with a reductive group `G` with compact centre and notes that the
results are easily reformulated in general (printed p. 2).

- Printed p. 2: `π(f) = ∫_G f(g) π(g) dg`, `⟨π, f⟩ = Tr π(f*)` with `f*(g) = f(g⁻¹)`; `J(G)` is
  the span of the `f − f^x`; `A(G)` is the space of `f ∈ D(G) = C^∞_c(G)` whose orbital
  integrals vanish on the regular non-elliptic conjugacy classes.
- Printed p. 3: `R(G)` is the complexified Grothendieck group of smooth representations of
  finite length, `R_I(G)` the span of the images of parabolic induction from proper parabolic
  subgroups, `R̄(G) = R(G)/R_I(G)` and `Ā(G) = A(G)/J(G)`.
- Printed p. 4: `G^e` is the set of regular elliptic elements, `f̌(x) = ∫_G f(g⁻¹ x g) dg` for
  `x ∈ G^e`, and `S` is the space of conjugation invariant functions on `G^e` whose germ at every
  semisimple elliptic element lies in a finite-dimensional space of germs defined in §3.
- Printed p. 5: Theorem C: `f ↦ f̌` induces an isomorphism `i : Ā(G) → S`. Theorem D: the
  restriction of characters to `G^e` induces an isomorphism `j : R̄(G) → S`.
- Printed p. 7: Theorem K gives the pseudo-coefficients of the square-integrable representations
  and their orbital integrals at the regular elliptic elements. The Conjecture states, for
  `f ∈ A(G)` and `x ∈ G^e`, `∫_G f(g⁻¹ x g) dg = ∑_π θ_π(x) ⟨π, f⟩`, the sum over the tempered
  `π` whose class is not in `R_I(G)`.

## Relation to the sources

*Through Lemme 1 of II.4.10.* Let `h` be as in the statement, let `γ` be regular elliptic and
let `χ` be continuous. The function `h^χ` above is HL's `h_χ` of II.2.6 for `ω = χ` and
`dz = μZ`, so `h^χ ∈ C^∞_c(G, χ)`. The centre preserves the regular elliptic set, so `h^χ` is
supported in it; the conjugacy class of a regular non-elliptic element does not meet that set,
so `h^χ` is elliptic in the sense of II.4.10. As `Z` is central, `Z \ G = G / Z`; the group
`G / Z` is unimodular, so the inversion `q ↦ q⁻¹` preserves `μ`, and
`Λ_h(γ) = ∫_{Z \ G} h^χ(g⁻¹ γ g) dμ(ḡ) = Λ(h^χ, γ)` for `dḡ = μ`. Lemme 1 for `ω = χ` gives
`Λ_h(γ) = ∑_π Θ_π(h^χ) conj Θ_π(γ)`, the sum over the discrete series with central character
`χ`, and by II.2.7 `Θ_π(h^χ) = Θ_π(h)` for the Haar measure `dg = dμZ dμ` on `G`. Only finitely
many terms are nonzero: `h` is bi-invariant under some compact open subgroup `K`, so `π(h)` has
image in the `K`-fixed vectors and `Θ_π(h) = 0` unless `π` has nonzero `K`-fixed vectors, and
only finitely many discrete series with a given central character have nonzero `K`-fixed
vectors (a finiteness theorem of Harish-Chandra). This gives the statement with the `ρ_i` the
finitely many such `π` and `a_i = Θ_{ρ_i}(h)`.

*Through the Proposition of II.4.9.* `Λ_h` is locally constant on the regular elliptic set,
invariant under conjugation, transforms by `conj χ` under the centre and vanishes outside a set
of regular elliptic classes that is compact modulo the centre and stays away from the
non-regular elements, so `conj Λ_h` lies in the pre-Hilbert space of II.4.9. Its coefficient
along `Θ_π` is a multiple of `⟨conj Λ_h, Θ_π⟩`, which by the Weyl integration formula on the
elliptic set is the conjugate of a multiple of `Θ_π(h)`; finitely many of them are nonzero, as
above. Then `conj Λ_h` minus the finite sum is orthogonal to every `Θ_π`, hence zero, and an
identity of locally constant functions holding almost everywhere holds at every point.

*Through Theorems C and D of Kazhdan.* For a group with compact centre, a function `h ∈ D(G)`
supported in `G^e` lies in `A(G)`, and Theorems C and D give `i(h + J(G)) = j(Π)` for some
`Π ∈ R̄(G)`: `ȟ` is, on `G^e`, the restriction of a finite linear combination of characters of
irreducible representations. The present statement is the corresponding assertion for
`GL_n(F)`, whose centre is not compact, with the `χ`-average over the centre and the orbital
integral over `G / Z`, and with the expansion in characters of discrete series with central
character `χ`. Kazhdan's Conjecture on printed p. 7 has the shape of Lemme 1: since
`Tr π(f*) = Θ_π̌(f)` and `θ_π̌ = conj θ_π` for unitary `π`, its coefficients are, after
replacing `π` by `π̌`, the `Θ_π(f)` multiplying `conj θ_π(x)`.

## Related statements in the Library

- `Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceStatement` states the existence,
  for an irreducible square-integrable `π` with central character `χ`, of a pseudo-coefficient
  whose `χ`-weighted central averages of orbital integrals at the regular elliptic elements are
  positive multiples of the conjugated character of `π`. The present statement concerns test
  functions supported in the regular elliptic set and does not mention pseudo-coefficients.
- `Langlands.BaseChange.EllipticCharacterOrthogonalityStatement` states the orthogonality
  relations of the characters of discrete series on the regular elliptic set; orthogonality
  alone does not give the completeness asserted here.
- `Langlands.JacquetLanglands.DivisionEllipticCompletenessStatement` states a completeness
  property of the characters of `Dˣ`, for a central division algebra `D` over `F`, tested on the
  character of a square-integrable representation of `GL_n(F)` carried to `Dˣ`; it concerns the
  inner form, not `GL_n(F)`.
