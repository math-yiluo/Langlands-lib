# The two-place trace identity from the global comparison

The module `Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceTraceIdentity`
states `DivisionTwoPlaceTraceIdentityStatement`. It is the identity of traces on
matching test functions at the two ramified places of a global division algebra
that Deligne–Kazhdan–Vignéras (DKV) obtain in §B.1.a–e by comparing simple trace
formulas, removing the places outside the ramified set and proving that the
division side is finite. The identity is stated for tests, before the passage to
character values.

## Notation

- `F` is a nonarchimedean local field of characteristic zero and `D` a
  finite-dimensional central division algebra over `F` with its `F`-module
  topology, both in `Type`, with `Module.finrank F D = (r + 1) ^ 2` and `0 < r`.
- `F₂` and `D₂` are a second such field and division algebra, in `Type`, with
  `Module.finrank F₂ D₂ = (r + 1) ^ 2`. The statement provides them, with all
  their instances, existentially.
- `GeneralLinear (r + 1) F` is `GL_(r+1)(F)`. All four local groups carry the
  Borel σ-algebra of their topology.
- `SmoothRep.{0, 0, 0} ℂ G` is the category of smooth complex representations
  of `G` with carriers in `Type`.
- `HasScalarCharacter ρ z ω` (`Langlands.Classification`) says that `ρ (z c)`
  acts by the scalar `ω c`; with `z = Units.map (algebraMap F D)` it says that
  the centre `Fˣ` of `Dˣ` acts through `ω`.
- `Whittaker.IsGeneric ψ r π` (`Langlands.Representation.Whittaker.GeneralLinear`)
  says that `π` is an irreducible admissible representation of `GL_(r+1)` with a
  nonzero Whittaker functional for the standard character built from the unitary
  additive character `ψ`.
- `UnitaryCentralCharacter ρ` (`Langlands.Representation.MatrixCoefficient.ModuloCenter`)
  is a smooth unitary character of the centre through which the centre acts.
- `SchwartzBruhat G` is the space of locally constant compactly supported complex
  functions on `G`, and `Character.distribution μ ρ hρ f` is the trace of the
  operator `ρ(f) = ∫ f(g) ρ(g) dμ(g)` of an admissible `ρ`.
- `IsEllipticSupported f` says that `f` vanishes off the regular elliptic set of
  `GL_(r+1)`, and `IsDivisionRegularSupported F D f'` that `f'` vanishes off the
  regular set of `Dˣ`.
- `AreMatching μ μ' f f'` (`Langlands.JacquetLanglands.DivisionMatching`) says
  that the orbital integrals of `f` vanish off the elliptic set and that the
  orbital integrals of `f` and `f'` (for the Haar measures `μ`, `μ'` and their
  quotients on centralizers) agree at every pair of corresponding elements.

## The statement

`DivisionTwoPlaceTraceIdentityStatement` says the following. Let `F`, `D`, `r`
be as above and let `B : SmoothRep.{0, 0, 0} ℂ Dˣ` be irreducible and admissible,
with `HasScalarCharacter B.representation (Units.map (algebraMap F D)) ω` for
some `ω : Fˣ →* ℂˣ` with `ω ^ k = 1` for some `k > 0`. The conclusion supplies:

1. `F₂`, `D₂` in `Type` as above.
2. A finite type `J` with at most one element (`Subsingleton J`), unitary
   additive characters `ψ₁` of `F` and `ψ₂` of `F₂`, and for each `j : J`
   representations `π₁ j` of `GL_(r+1)(F)` and `π₂ j` of `GL_(r+1)(F₂)`,
   generic for `ψ₁` and `ψ₂` (`hπ₁`, `hπ₂`) and with unitary central
   characters.
3. A finite type `I`, representations `τ i` of `Dˣ` and `σ i` of `D₂ˣ`,
   irreducible and admissible (`hτ`, `hσ`), and multiplicities `m i : ℕ`, all
   positive.
4. An index `i₀ : I` with `τ i₀` equivalent to `B` and `σ i₀` equivalent to
   the trivial representation of `D₂ˣ` on `ℂ`.
5. Haar measures `μ₁`, `μ₁'`, `μ₂`, `μ₂'` on `GL_(r+1)(F)`, `Dˣ`,
   `GL_(r+1)(F₂)` and `D₂ˣ`.

For all `f₁`, `f₁'`, `f₂`, `f₂'` in `SchwartzBruhat` of these four groups with
`IsEllipticSupported f₁`, `IsDivisionRegularSupported F D f₁'`,
`AreMatching μ₁ μ₁' f₁ f₁'` and the same three conditions for `f₂`, `f₂'`, the
traces satisfy

`∑ j, tr (π₁ j)(f₁) · tr (π₂ j)(f₂) = ∑ i, tr (τ i)(f₁') · (m i · tr (σ i)(f₂'))`,

with the traces taken for `μ₁`, `μ₂`, `μ₁'` and `μ₂'`.

## Why the statement is true

This follows DKV §B.1.a–e with `m = 1`; see also the outline in the page of
`Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceIdentity`.

1. *Globalization.* Choose a number field `K` with finite places `v ≠ w` and
   `K_v ≅ F`, and a central division algebra `A` over `K` with invariants
   `inv(D)` at `v`, `-inv(D)` at `w` and `0` elsewhere
   (Albert–Brauer–Hasse–Noether). Then `D ≅ A ⊗ K_v` and `D₂ = A ⊗ K_w` has
   degree `r + 1`; put `F₂ = K_w`. Since `ω` has finite order, there is a
   unitary Hecke character of finite order with component `ω` at `v` and
   trivial component at `w` (Grunwald–Wang). DKV §B.1.g and Appendix 3
   globalize `B` at `v` and the trivial representation at `w` to an
   automorphic representation `Π'` of `Aˣ(𝔸_K)` with this central character,
   supercuspidal at a place `u ∉ {v, w}`.
2. *Comparison* (§B.1.a, printed p. 78). For global test functions with equal
   components outside `S = {v, w}`, a supercuspidal coefficient at `u`,
   regular elliptic support at `v` and matching orbital integrals at `v` and
   `w`, the simple trace formulas for `GL_(r+1)` and `Aˣ` give
   `trace R(φ) = trace R'(φ')`.
3. *Removing the places outside `S`* (§B.1.b, printed pp. 78–79). Fixing the
   component of `Π'` outside `S` by the separation argument of Jacquet and
   Langlands gives
   `∑ N(π_S) trace π_S(φ_S) = ∑ N'(π'_S) trace π'_S(φ'_S)` for matching
   `φ_S`, `φ'_S` on the product over `S`, where `N`, `N'` are automorphic
   multiplicities with the fixed outside component.
4. *The split side* (§B.1.c, printed p. 79). Strong multiplicity one leaves at
   most one term, of multiplicity one. Its local components are generic by
   Shalika's theorem, and they have unitary central characters.
5. *The division side* (§B.1.d–e and Appendix 2). The lemma of §B.1.d
   (printed pp. 79–80) bounds the local conductors and gives fixed vectors at a
   level determined by the conductor. §B.1.e (printed pp. 80–81) compares the
   global functional equations to obtain a common level and, with the
   fixed-level count of Appendix 2 (printed pp. 108–109), the finiteness of the
   division sum. The term `Π'` contributes `B ⊗ 1` with a positive
   multiplicity.

Product test functions `f₁ ⊗ f₂` with regular elliptic support at both places
are among the `φ_S` of step 3, and their traces factor as products of local
traces.

## Derived content and differences from the sources

- DKV work with the product groups `G_S`, `G'_S` and with test functions that
  transform by `ω⁻¹` under the centre for a fixed central character `ω`
  (§A.1.a, printed p. 42). The statement uses product tests on the two local
  groups that are compactly supported on the groups, with regular elliptic
  support at both places. A compactly supported test `f` gives the weighted
  projection `f_ω(g) = ∫_Z f(zg) ω(z) dz`, which transforms by `ω⁻¹`. With `dg`
  disintegrated as `dz d(gZ)`, a representation with central character `ω` has
  the same integrated operator on `f` and on `f_ω`. Use the same central Haar
  measure and the same character for the split and the division test at each
  place. Correspondence is preserved by simultaneous central translation, so
  integrating matching orbital integrals with the same weight preserves
  matching.
- The split side is indexed by a finite type with at most one element because
  the global argument gives at most one cuspidal term (§B.1.c). It may be
  empty a priori. The division side does not vanish on all matching tests.
  The irreducible division representations are finite-dimensional, so they
  act trivially on a common neighbourhood of the identity. On a test `f'`
  supported there, the trace of such a representation `V` is
  `dim V · ∫ f' dμ`. At each division place choose a nonnegative test of
  positive Haar mass supported in the regular set inside that neighbourhood.
  The theorem `Langlands.JacquetLanglands.divisionRegularTransfer` supplies a
  matching split partner. The positive multiplicities and the distinguished
  index then make the division sum positive, so the identity forces the split
  term to exist. Tests of Haar integral one give exactly the dimensions.
- The division side is a finite family of pairs with positive multiplicities;
  the pairs need not be pairwise inequivalent.
- The Haar measures are existential: DKV choose compatible measures on the
  global groups and their centralizers (§B.1.a, condition 4).
- The central character `ω` of `B` is assumed to have finite order, so that
  the global central character can be prescribed directly. The reduction to
  this case by a unitary unramified twist is in the page of
  `Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceIdentity`
  (step 2 there).
- Fields and carriers are in `Type`, and only degree `r + 1 > 1` is covered.
- `CharZero F` is DKV's hypothesis.

## Sources

- P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres
  centrales simples p-adiques*, in J. N. Bernstein, P. Deligne, D. Kazhdan,
  M.-F. Vignéras, *Représentations des groupes réductifs sur un corps local*,
  Hermann, 1984, pp. 33–117. Registered as
  `bdkv-1984-representations-local-field` (printed page = PDF page − 4):
  - §B.1.a, printed p. 78: the conditions on the global test functions and
    the comparison `trace π(φ) = trace π'(φ')`;
  - §B.1.b, printed pp. 78–79: the removal of the places outside `S`;
  - §B.1.c, printed p. 79: strong multiplicity one, Shalika's theorem;
  - §B.1.d, printed pp. 79–80: the local conductor and fixed-vector lemma;
  - §B.1.e, printed pp. 80–81, and Appendix 2, printed pp. 108–109: the
    common level and the finiteness of the division sum;
  - §A.1.a, printed p. 42: test functions transforming by `ω⁻¹`;
  - §B.1.g, printed pp. 81–82, and Appendix 3, printed pp. 110–112:
    globalization.
- E. Artin and J. Tate, *Class Field Theory*, AMS Chelsea edition (2009),
  Chapter X, §2, Theorem 5, printed p. 80 (PDF p. 89). Registered as
  `artin-tate-2009-class-field-theory`: Hecke characters of finite order with
  prescribed local components.
