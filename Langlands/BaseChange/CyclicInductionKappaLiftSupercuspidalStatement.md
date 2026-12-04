# `κ`-lifts of supercuspidal representations with distinct conjugates

The module `Langlands.BaseChange.CyclicInductionKappaLiftSupercuspidalStatement` states, as the
proposition `CyclicInductionKappaLiftSupercuspidalStatement.{u, v, uV, uW}`, that every
irreducible admissible `κ`-lift (`IsKappaLift`, module `Langlands.BaseChange.KappaLift`) of an
irreducible supercuspidal representation `τ` of `GL_m(E)` that is isomorphic to none of its
Galois conjugates `τ ∘ σ₀^k`, `0 < k < d`, is supercuspidal
(`GeneralLinear.IsSupercuspidal`). The module states the proposition and does not prove it.

This is Henniart–Herb, Proposition 5.5, in the case where the stabilizer of `τ` in
`Gal(E/F)` is trivial.

## Notation (Library and Mathlib)

- `IsCyclicAlgebra σ₀ d` (module `Langlands.BaseChange.Norm`): `E/F` is cyclic of degree `d`
  with generator `σ₀`.
- `LocalClassField.normSubgroup F E` (module `Langlands.ClassFieldTheory.Local.Norms`): the
  norm group `N_{E/F}(E^×)` in `F^×`. The character `κ : Fˣ →* Circle` is continuous with this
  kernel, so `κ` has order `d` and defines `E` by local class field theory.
- `GeneralLinear.IsSupercuspidal τ` (module
  `Langlands.Representation.Classification.Supercuspidal`): `τ` is admissible (first component
  `hτ.1`) and its Jacquet coinvariants vanish along every proper block parabolic subgroup and
  its conjugates. `τ.IsIrreducible` is Mathlib's irreducibility of a representation.
- `IsSigmaStable (σ₀ ^ k) m τ` (module `Langlands.BaseChange.TwistedCharacter`): `τ` is
  isomorphic to its conjugate `τ ∘ entrywiseAut (σ₀ ^ k) m`, `g ↦ τ(g^{σ₀^k})`.
- `IsAdmissible π` (smooth with finite-dimensional fixed vectors under every compact open
  subgroup) is the admissibility used by the trace `twistedDistribution`.
- `IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c` (module `Langlands.BaseChange.KappaLift`): `c ≠ 0`,
  `A ≠ 0` and `π(g) A = κ(det g) A π(g)` for every `g` (`IsKappaIntertwiner`), and
  `tr(π(φ) ∘ A) = c · tr τ(f)` for all Haar measures and all Schwartz–Bruhat functions `φ` on
  `GL_{md}(F)` and `f` on `GL_m(E)` that have matching `κ`-orbital integrals
  (`AreKappaMatching`, transfer factors fixed by `b`, `σ₀` and `e₀`), with `φ` supported in the
  regular semisimple set and `f` supported in the elements whose image under the embedding
  `restrictionEmbedding b m` is regular semisimple.

## Statement

`CyclicInductionKappaLiftSupercuspidalStatement.{u, v, uV, uW}` has the same universes, field
data and transfer data as `CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW}` (module
`Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement`). It quantifies over a
nonarchimedean local field `F : Type u` of characteristic zero; a nonarchimedean local field
`E : Type v` with `[Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]`;
`σ₀ : E ≃ₐ[F] E` and `d m : ℕ` with `IsCyclicAlgebra σ₀ d` and `0 < m`; a continuous
`κ : Fˣ →* Circle` with `κ.ker = LocalClassField.normSubgroup F E`; an `F`-basis
`b : Module.Basis (Fin d) F E` of `E`; and `e₀ : E` with `e₀ ≠ 0` and
`σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀`. The topological instances on `GL_{md}(F)` and `GL_m(E)` are
the Library's `LocalFieldTopology.generalLinear_*`.

The claim: for every complex vector space `W : Type uW` and every
`τ : Representation ℂ (GeneralLinear m E) W` with `hτ : GeneralLinear.IsSupercuspidal τ`,
`τ.IsIrreducible`, and `¬ IsSigmaStable (σ₀ ^ k) m τ` for every `k` with `0 < k < d`; and for
every complex vector space `V : Type uV`, every
`π : Representation ℂ (GeneralLinear (m * d) F) V` with `hπ : IsAdmissible π`, every linear
endomorphism `A` of `V` and every `c : ℂ` such that `π.IsIrreducible` and
`IsKappaLift b κ σ₀ e₀ τ hτ.1 π hπ A c`, the representation `π` satisfies
`GeneralLinear.IsSupercuspidal π`.

The statement composes with `CyclicInductionDiscreteSeriesLiftStatement`: when `τ` is in
addition square-integrable modulo the centre, the `κ`-lift given there is irreducible and
admissible and satisfies `IsKappaLift` with the admissibility proof `hτ.isAdmissible`, which
is the same proposition as `hτ.1`.

## Formulation

- Henniart–Herb (§3.7, Definition, printed p. 141) call an irreducible admissible `π` with
  `π ≅ κπ` a `κ`-lift of the irreducible admissible `τ` if, for one (equivalently every)
  nonzero intertwiner `A` with `A π(g) = κ(g) π(g) A`, the twisted trace `tr(π(φ) A)` equals
  `c · tr τ(f)` for a nonzero constant `c` and all matching `φ`, `f` supported in the regular
  set. `IsKappaLift` writes the intertwining relation in the inverse direction,
  `π(g) A = κ(det g) A π(g)`, which agrees with their covariance in §3.9; the page of the module
  `Langlands.BaseChange.KappaLift` explains the conventions and the Haar measures.
- Henniart–Herb speak of "its `κ`-lift". By §3.9, Corollary (ii) (printed p. 143), the twisted
  characters of the `κ`-stable irreducible admissible representations are linearly independent
  on the regular set, so a `κ`-lift of `τ` is unique up to isomorphism; for essentially
  square-integrable `τ` it is the generic lift of Theorem 5.1(a)(i) (printed p. 151). The
  statement therefore asserts supercuspidality of every irreducible admissible `π` satisfying
  `IsKappaLift` with some `A` and `c`; it does not assert that a lift exists.
- The stabilizer of `τ` in `Gal(E/F)` is trivial exactly when `τ` is isomorphic to none of
  `τ ∘ σ₀^k`, `0 < k < d`. Henniart–Herb write "cuspidal" for supercuspidal. The proposition
  does not require `τ` to be square-integrable (unitary central character).

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`, file
`/home/taskhub/central-library/Henniart-Herb--Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)--1995.pdf`
(PDF page = printed page − 130).
[DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)

Proposition 5.5 (printed p. 152): let `τ` be cuspidal with stabilizer of order `d₁` in
`Gal(E/F)`; then its `κ`-lift is `I(π₁ × κπ₁ × ⋯ × κ^{d₁−1}π₁)` with `π₁` cuspidal and with
stabilizer `κ^{d₁ℤ}` in `κ^ℤ`. For `d₁ = 1` the lift is `π₁` itself, which is the statement
here.

## Proof in the source

Henniart and Herb argue as follows (printed pp. 152–153). Here `d₁` is the order of the
stabilizer of `τ` in `Gal(E/F)`.

1. By Corollary 2 of §5.3 (the lift of an essentially discrete `τ` is `κ`-elliptic, by the
   character identity (3.11) and the linear independence of elliptic characters in
   Proposition 5.2, which rests on the Jacquet–Langlands correspondence), `π` is
   essentially `κ`-discrete, and `κ`-discrete when `τ` is discrete.
2. By the Lemma of §5.3 (cited in the proof as Proposition 5.3), `π` is
   `I(π₁ × κπ₁ × ⋯ × κ^{e₁−1}π₁)` with `π₁` essentially discrete (discrete when `π` is
   `κ`-discrete) and with stabilizer `κ^{e₁ℤ}` in `κ^ℤ`. The number `e₁` of factors is
   determined by `π`; at this point it is not known to be related to `d₁`.
3. Theorem 5.1(b) (printed p. 151) expresses the Rankin–Selberg `L`-function of a pair of lifts
   `π`, `π'` of `τ`, `τ'` through the Galois conjugates:
   `L(π × π', s) = ∏_{g ∈ Gal(E/F)} L(τ × τ'^g, s)`. It is applied with `τ'` the contragredient
   of `τ`. Because `τ` is cuspidal, the right side has a pole of order `d₁` at `s = 0` and no
   other real pole (§2.5, Fact 1).
4. By §2.5, Fact 3, `L(π × π̌, s)` is also the product of the `L(κ^{i+j}π₁ × π̌₁, s)` over
   `1 ≤ i, j ≤ e₁`. In particular `L(π₁ × π̌₁, s)` has no real pole other than `s = 0`, so
   `π₁` is cuspidal (§2.5, Fact 2).
5. With `π₁` cuspidal, the factors in step 4 show that `L(π × π̌, s)` has a pole of order `e₁`
   at `s = 0`. Comparing with step 3 gives `e₁ = d₁`.

For trivial stabilizer, `d₁ = 1`, so `e₁ = 1` and `π = π₁` is supercuspidal. Theorem 5.1 is
deduced from Theorem 8.1 and Proposition 4.5(b) (printed p. 150), and Theorem 8.1 is proved in
§§7–8 by a global trace formula comparison. A proof of this proposition along the source
therefore needs the equality of `L`-functions of pairs for lifts.

## Related statement

`CyclicLocalInductionSupercuspidalCriterionStatement` (module
`Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction`) states the
corresponding supercuspidality implication in prime degree `d`, with premise
`IsCyclicLocalInductionOf` instead of `IsKappaLift`. That predicate (module
`Langlands.BaseChange.CyclicLocalInduction`) is the characterization of local cyclic
induction in Henniart (2012), Theorem 6, printed p. 7: both representations are smooth,
unitarizable and generic, the downstairs representation is isomorphic to its twist by
`κ ∘ det` for a character `κ` whose kernel is the norm subgroup, and its cyclic base change
(`HasSigmaOrbitProductLift`, a `σ`-lift in the sense of `IsSigmaLift`) is the normalized
parabolic induction of all the Galois conjugates of the upstairs representation.
