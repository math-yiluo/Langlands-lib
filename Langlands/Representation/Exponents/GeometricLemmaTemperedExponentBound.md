# Non-strict exponent bounds for induced square-integrable representations

Lean module: `Langlands.Representation.Exponents.GeometricLemmaTemperedExponentBound`.

Let `G` be a group scheme over a nonarchimedean local field `k`, and let `P = M N` and
`Q = L U` be represented parabolics of `G` (closed subgroups with rational Levi
subgroups and geometric unipotent radicals). Suppose that `Q` is the dynamic parabolic of
a cocharacter `λ` of `G`, so that `L = Z_G(λ)` and `U = U_G(λ)`, and that `λ` factors as
`mu` through a split component `A` of `L`. The main theorem of this module is the
following. Let `σ` be a smooth representation of `M(k)` that is square integrable modulo
the centre. Then every exponent `χ` of `A(k)` on `r_Q i_P σ` (normalized induction
followed by the normalized Jacquet functor) satisfies `‖χ(mu(t))‖ ≤ 1` for every unit `t`
whose powers tend to `0`.

No hypothesis on the relative ranks of `M` and `L`, or on the conjugacy of `M(k)` and
`L(k)`, is made. Under such hypotheses the module
`Langlands.Representation.Exponents.GeometricLemmaNonconjugateExponentBound` proves the
strict inequality `‖χ(mu(t))‖ < 1`; the proof here follows that one and differs only in
the pieces where the strict bound may fail. [Strict bound](GeometricLemmaNonconjugateExponentBound.md)

## Declarations

### One piece (namespace `Langlands.Aubert.General.RepresentedParabolic.GeometricLemmaIntersectionDatum`)

A `GeometricLemmaIntersectionDatum D` for a point `z` of `G(k)` consists of a parabolic
`P' = M' N'` of `M`, a parabolic `Q' = L' U'` of `L` and an isomorphism `φ : L' ≅ M'`
compatible with conjugation by `z`. The module
`Langlands.Representation.Geometric.RepresentedGeometricLemmaStatement` defines it and its
piece functor `D.pieceFunctor = i^L_{Q'} ∘ ι ∘ r^M_{P'}`.

- `norm_cocharacterPoints_le_one_of_piece` (**non-strict bound on one piece**): with
  `hlamL : range (lQ ≫ q) = Z_G(λ)`, `hlamU : range (rQ ≫ q) = U_G(λ)`, a split component
  `a : A → L` and a cocharacter `mu` of `A` with `mu ≫ a ≫ lQ ≫ q = λ`, let `σ` be square
  integrable modulo the centre of `M(k)` (`IsSquareIntegrableModCenter`) and let `χ` be a
  generalized eigencharacter of `A(k)` on `D.pieceFunctor.obj σ`. Then `‖χ(mu(t))‖ ≤ 1`
  whenever `t^n → 0`.

### Glued functor (namespace `Langlands.Aubert.General.RepresentedParabolic`)

- `norm_cocharacterPoints_le_one_of_isGluedFrom` (**main theorem**): suppose
  `leviJacquetInductionFunctor` (the functor `r_Q ∘ i_P` on representations of `M(k)`) is
  glued from the pieces of a finite family of intersection data `D i` (`IsGluedFrom`).
  Under the hypotheses of the piece theorem, every generalized eigencharacter `χ` of `A(k)`
  on `r_Q i_P σ` satisfies `‖χ(mu(t))‖ ≤ 1` whenever `t^n → 0`.

## Proof of the piece bound

Let `χ` be an exponent of `A(k)` on the piece of `D`. Steps 1 and 2 are those of the
strict piece bound `norm_cocharacterPoints_lt_one_of_piece`.

1. `exists_isSplitComponent_factor` gives a split component `a' : A' → L'` and a map
   `f : A → A'` relating `a` and `a'`. `exists_isNormalizedJacquetExponent_of_piece` then
   gives a normalized Jacquet exponent `ψ` of `σ` along `P'`, for the split component
   `a' ≫ φ` of `M'`, with `χ = ψ ∘ f` on points. The admissibility of `r^M_{P'} σ`, which
   that lemma needs, is `arbitraryParabolicJacquetAdmissibility`. So `‖χ(mu(t))‖` is
   `‖ψ(a0)‖`, where `a0` is the image of `t` under the cocharacter `mu ≫ f` of `A'`.
2. Through the maximal split torus of `D` (`exists_factor_leviTorus`), `mu` gives a
   cocharacter `ξ` of `M` whose image in `G` is `zλz⁻¹`, and the image of `a0` in `M(k)`
   is `ξ(t)`. Then `M' = Z_M(ξ)` and `N' = U_M(ξ)` (`range_levi_eq_centralizer`,
   `range_radical_eq_unipotent`).
3. *Central case.* Suppose `ξ` pairs to zero with every relative root of `M`. Then `ξ` is
   central in `M` (`rootAnnihilatorCentrality`), so `ξ(t)` lies in the centre of `M(k)`.
   Square integrability modulo the centre includes a unitary central character `c` of `σ`
   (`UnitaryCentralCharacter`). On the normalized Jacquet module, a generalized
   eigencharacter takes at a central point the value of the central character
   (`normalizedJacquet_generalizedEigencharacter_apply_eq_centralCharacter`, module
   `Langlands.Representation.Exponents.CasselmanCentralDirections`), so
   `ψ(a0) = c(ξ(t))`, which has norm one.
4. *Other case.* Otherwise some relative root `α` of `M` pairs positively with `ξ` (if
   the pairing is negative, replace `α` by `-α`, by `relativeRootNegation`). A nontrivial
   rational point `x` of its root subgroup (`RelativeRoot.exists_rootPoint_actual`) lies
   in `U_M(ξ) = N'` (`RelativeRoot.subgroup_le_dynamicUnipotent`). The necessity half of
   Casselman's criterion, `norm_lt_one_of_squareIntegrable_dynamic_of_eq` (module
   `Langlands.Representation.Exponents.CasselmanNecessity`), gives `‖ψ(ξ(t))‖ < 1`, and in
   particular `‖χ(mu(t))‖ ≤ 1`.

In the strict theorem the central case is excluded by the rank and nonconjugacy
hypotheses; here it contributes the value one.

The glued theorem follows from the piece bound: a generalized eigencharacter of a glued
functor is one of some piece (`IsGluedFrom.exists_isGeneralizedEigencharacter`).

## Mathematical origin

The statement is the inequality `Re(χ) ∈ +ā^{G*}_{P'}` of Casselman's temperedness
criterion (Waldspurger, Proposition III.2.2, printed p. 265), for the representation
`I_P^G σ`, evaluated at a point `mu(t)` of the split component in the closed negative
chamber. That `I_P^G σ` is tempered when `σ` is (Waldspurger, Lemma III.2.3, printed
pp. 266–267) is proved there with the computation of the Jacquet modules of an induced
representation: the exponents of `(I_P^G σ)_{P'}` are the `w`-conjugates of the exponents
of the Jacquet modules of `σ` along the parabolics `M ∩ w⁻¹P'w`. The pieces of the
geometric lemma of Bernstein and Zelevinsky (Lemma 2.12, printed p. 448), in the
represented form `representedGeometricLemma`, play that role here.

The square-integrable case is the one proved, and the argument is specialized to it:

- a square-integrable representation has a unitary central character, which gives the
  pieces where the transported cocharacter is central;
- on the other pieces, Casselman's criterion for square-integrable representations
  (Waldspurger, III.1.1, printed p. 263) gives the strict inequality.

[Waldspurger (2003), III.1.1, III.2.2 and III.2.3, printed pp. 263–267](https://doi.org/10.1017/S1474748003000082)

[Bernstein and Zelevinsky (1977), Lemma 2.12, printed p. 448](https://doi.org/10.24033/asens.1333)
