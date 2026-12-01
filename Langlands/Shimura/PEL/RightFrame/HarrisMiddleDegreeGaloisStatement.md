# The middle-degree Galois representation of Clozel's transfer

The module `Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGaloisStatement` states
three ingredients of the geometric endpoint `HarrisEvenGeometricMultiplicityStatement` of
Harris's Theorem 1.2 with multiplicity, on the Library's CM Shimura varieties of Harris's
signature (namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`):

- `HarrisMiddleDegreeGoodPrimesStatement`: Kottwitz's good primes for a level and an
  admissible representation `π_f`;
- `CMHarrisLambdaLevelComparisonsStatement`: the comparisons between the cohomology at a
  level and the cohomology of the tower that Kottwitz's middle-degree statement takes as
  hypotheses, with `CMHarrisLambdaLevelComparisonsReductionStatement`, which derives them
  from the Library's `CMHarrisLambdaTowerAdmissibleContinuousStatement`;
- `HarrisMiddleDegreeGaloisStatement`: an output of Clozel's transfer occurring in the
  middle degree gives, for every prime `ℓ` and every `ℂ ≅ ℚ̄_ℓ`, a Galois representation in
  Clozel's arithmetic normalization with a positive multiplicity.

None of them is proved in this module. All three are `Prop`-valued definitions.

## Setting

As in the module `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularStatement`:
`E` is a totally real field, `F` a CM quadratic extension of `E`, `A` a finite-dimensional
`F`-algebra, `D : CentralSimpleUnitaryData E F A (r + 1)` a central simple algebra of
degree `n = r + 1` with an involution of the second kind (its similitude group `G` has
finite adelic points `D.rationalInvolution.FiniteAdelicPoints`), `L` an imaginary
quadratic field with `τ₀ : L → ℂ`, and `C` Harris's signature charts for `D` with respect
to the CM section `harrisCMSection E (algebraMap L F) τ₀`. The second and third statements
also take the Library's prerequisites of the PEL moduli problem (`preservation`, …,
`htor`), its representability `q : CMRepresentabilityStatement …`, the dual abelian scheme
statements `existence` and `geometry`, and the coarse rigidity `hRigid` at every small
level, which together define the tower `cmGeometricSchemeTower` and its `λ`-adic cohomology
`H^i(S, W)_λ`. Here `K` is a number field, `ρ` an algebraic representation of `G` over `K`
on a finite-dimensional space `W` (the coefficient system), `ℓ` a finite place of `ℚ`,
`λ` a place of `K` above `ℓ` (`lam : FinitePlacesAbove K ℓ`), `K_λ` the completion, and
`π_f ⊗ K_λ` the extension of scalars of `π_f`.

## `HarrisMiddleDegreeGoodPrimesStatement`

For every small level `U` (`SmallCMLevel D`), every number field `K` and every
representation `π_f` of `G(A_f)` on a `K`-vector space `V` which is admissible
(`Langlands.IsAdmissible`) and irreducible after extension of scalars to an algebraic
closure `K̄`, there is a finite set `S₂` of rational primes such that for every prime
`p₀ ∉ S₂`:

1. `F` is unramified at `p₀` (`KottwitzUnramified.IsUnramifiedAt`: every place of `F` above
   `p₀` has ramification index one);
2. there is a standard unramified chart `ch : UnramifiedChart D.toSecondKindInvolution p₀ n`
   (matrix coordinates `ℚ_{p₀} ⊗ A ≅ ∏_{w ∣ p₀} M_n(F_w)` in which the involution has the
   standard antidiagonal form) and a subgroup `K^{p₀}` of `G(A_f^{p₀})` such that the
   splitting `G(A_f) ≅ G(ℚ_{p₀}) × G(A_f^{p₀})` (`finiteAdelicPointsSplit`) carries `U` onto
   `ch.level × K^{p₀}`, where `ch.level` is the group of points whose matrix coordinates and
   those of their inverses are integral;
3. `π_f ≅ π_{p₀} ⊗ π^{p₀}` for a smooth representation `π_{p₀}` of `G(ℚ_{p₀})` over `K`
   (`SmoothRep`) and a representation `π^{p₀}` of `G(A_f^{p₀})` over `K` (`Rep`), the two
   factors acting through the projections of `G(A_f)` to `G(ℚ_{p₀})` and `G(A_f^{p₀})`.

These are the analogues, in the Library's setting, of Kottwitz's conditions (a) and (b) on
the primes outside `S_bad` (1992, printed pp. 655–656: `G` unramified at `p` and the level
a product with hyperspecial `p`-component) together with the decomposition
`π_f = π^p ⊗ π_p` of printed p. 657. They
are the hypotheses on `p₀` of the Library's `RightFrame.CMHarrisKottwitzRegularMiddleDegreeStatement`
and of the matching clause of `RightFrame.IsClozelSimilitudeTransfer`, which quantify
over every chart with level the `p₀`-component of `U` and every such factorization; the
statement supplies them at almost every prime.

Why they hold: `F` is unramified at all primes not dividing its discriminant. A choice of an
order of `A` gives standard charts at almost every prime, whose levels are hyperspecial,
hence maximal compact; `U` contains the product of these groups over almost all primes
with an open subgroup at the others, so its projection to `G(ℚ_{p₀})` is the chart level
for almost every `p₀`, and `U` then contains `ch.level × 1`, which gives the product
decomposition. For the factorization: `π_f` is smooth, so it has nonzero vectors fixed by
an open compact subgroup whose `p₀`-component is the chart level for almost every `p₀`;
over `K̄`, `π_f ⊗ K̄ ≅ π_{p₀} ⊗ π^{p₀}` with `π_{p₀}` irreducible admissible (Flath 1979,
Theorem 1, stated for complex representations; its argument, with the normalized
idempotents of compact open subgroups and finite-dimensional irreducible Hecke modules,
applies unchanged over an algebraically closed field of characteristic zero such as `K̄`),
and `π_{p₀}` is then spherical. The spherical Hecke algebra of
`ch.level` is commutative and acts on the `K`-rational space of `ch.level`-invariants of
`π_f` by scalars lying in `K`; the corresponding unramified representation and the
prime-to-`p₀` factor (the `ch.level`-invariants, a representation of `G(A_f^{p₀})`) are
defined over `K`.

## `CMHarrisLambdaLevelComparisonsStatement`

Parameters: `K`, `ρ` and the small level `U`; universe parameters `wS, wR` (those of the
derived categories of the level sheaves and of the coefficient modules).

If `A` is a division algebra (`∀ a ≠ 0, IsUnit a`), then for every representation `π_f`
of `G(A_f)` over `K` that is admissible, every finite place `ℓ` of `ℚ` with
derived-category instances for the level sheaves and the coefficient modules, every place
`λ` of `K` above `ℓ` and every degree `i`:

1. the fixed-vector comparison `CMHarrisLambdaTowerFixedVectorComparison` holds in degree
   `i`: for every small level `U'`, the map `H^i(S_{U'} ×_F F̄, W)_λ → H^i(S, W)_λ` is
   injective with image the vectors fixed by the ordinary level of `U'`;
2. the action of `Gal(F̄/F)` on `H^i(S_U ×_F F̄, W)_λ` is continuous
   (`CMHarrisLambdaCohomologyContinuous`: every orbit map is continuous for the module
   topology over `K_λ`);
3. the Hecke multiplicity space
   `Hom_{H(U)}((π_f ⊗ K_λ)^U, (H^i(S, W)_λ ⊗_{K_λ} K_λ)^U)`, for the level Hecke algebra
   `H(U)` over `K_λ`, is finite-dimensional over `K_λ`.

These are the comparison hypotheses of
`RightFrame.CMHarrisKottwitzRegularMiddleDegreeStatement` at the coefficient place `λ`.
Item 1 in every degree `i` is its hypothesis `hfix : ∀ i, fixedComparison(i)`, which both
its nonvanishing equivalence (`a ≠ 0` exactly when the middle-degree multiplicity space
is nonzero) and its Euler-polynomial clause require. Items 2 and 3 in the single degree
`n − 1` are its hypothesis `hcont` and its instance `levelFinite(n − 1)`, under which the
Euler-polynomial clause describes the middle-degree Hecke multiplicity space
`cmHarrisLambdaHeckeMultiplicityObjects`. As there, fixed vectors are taken under the
ordinary level `inverseOpposite U.obj` of the small level `U`.

## `CMHarrisLambdaLevelComparisonsReductionStatement`

If `CMHarrisLambdaTowerAdmissibleContinuousStatement.{wS, wR}` holds for every `ℓ`, every
choice of the instances, every `λ` and every degree, then
`CMHarrisLambdaLevelComparisonsStatement.{wS, wR}` holds (for the same `K`, `ρ`, `U`).

The argument: the tower statement gives, for a division algebra, the fixed-vector
comparison (item 1), the admissibility of `H^i(S, W)_λ` as a representation of `G(A_f)`,
and the continuity of the Galois action on the vectors fixed by every compact open
subgroup. The comparison is a `Gal(F̄/F)`-equivariant `K_λ`-linear isomorphism
(`cmHarrisLambdaTowerFixedLegIso`) between finite-dimensional spaces, hence a homeomorphism
for the module topologies, and carries the continuity on the fixed vectors to the level
cohomology (item 2). The space in item 3 is a subspace of the linear maps between
`(π_f ⊗ K_λ)^U`, finite-dimensional because `π_f` is admissible, and the `U`-fixed vectors
of `H^i(S, W)_λ ⊗_{K_λ} K_λ`, finite-dimensional because `H^i(S, W)_λ` is admissible.

## `HarrisMiddleDegreeGaloisStatement`

Universe parameters `wS, wR, uV` (`uV` is the universe of the carrier of the Galois
representation in the conclusion). Suppose that `𝔸_F / F` is compact (the standing
hypothesis under which the Library's cuspidal classes are defined), that `A` is a division
algebra (`D.IsDivision`), and that `3 ≤ n` or the totally real field has a real place
other than the distinguished place of `C`. Let `c` be a cuspidal class of `GL_n` over `F`,
and let `K`, `j : K → ℂ`, `π_f` over `K`, `ρ` over `K` and a small level `U` be an output of
Clozel's transfer for `c`, `RightFrame.IsClozelSimilitudeTransfer D C c j π_f ρ U`: `π_f`
is admissible and irreducible over `K̄`, `ρ` is irreducible over `K̄` of regular highest
weight, and there are a finite set of primes, an algebraic Hecke character `μ` of `F` and
a spectrum `s` of `c` such that at the good primes `p₀`, for every `θ : ℂ → ℚ̄_{p₀}` whose
place `w = v_θ` of `F` is not in the exceptional set `s.exceptional`, a right-frame
Kottwitz polynomial of the component `π_{p₀}` exists and every such polynomial `P` has,
through `j`, the roots `q_w^{(n−1)/2} μ_w(ϖ_w) tᵢ` for every uniformizer `ϖ_w` (`tᵢ` the
eigenvalues of `s` at `w`). The transfer says nothing at the places `v_θ ∈ s.exceptional`. Suppose given derived-category instances for every `ℓ` (for the level sheaves at
every small level, in `wS`, and for the coefficient modules, in `wR`), and suppose that
`π_f` occurs in the middle degree (`CMHarrisMiddleDegreeOccurs.{wS, wR}`: for every `ℓ`,
every choice of the instances and every `λ`, under the fixed-vector comparison in degree
`n − 1` the Hecke multiplicity space in degree `n − 1` is nonzero).

Conclusion: for every prime number `ℓ` and every ring isomorphism `ιℓ : ℂ ≅ ℚ̄_ℓ`
(`ℚ̄_ℓ = PadicAlgCl ℓ`, the algebraic closure of `ℚ_ℓ` with the extended `ℓ`-adic norm),
there are `a > 0` and a continuous finite-dimensional representation
`R : Objects.{0, 0, uV} F ℚ̄_ℓ` of `Gal(F̄/F)` of dimension `a n` with
`IsClozelAssociatedAt.{0, 0, uV, 0} c ιℓ R a`: for some spectrum `s'` of `c` (through a
presentation with local factors in the universe `0`), at all but finitely many finite
places `w ∉ s'.exceptional`, `R` is unramified at `w` with Euler polynomial
`ιℓ((∏ᵢ (1 − q_w^{(n−1)/2} tᵢ X))^a)`, the `tᵢ` the eigenvalues of `s'` at `w`; that is,
`L(R_w, s) = L(c_w, s − (n − 1)/2)^a`.

The statement is per datum: it concerns one transfer output, and it carries the
derived-category instances as hypotheses because the occurrence hypothesis and the
cohomology are stated under them; the conclusion does not depend on them.

The intended derivation, at a fixed `ℓ` and `ιℓ`:

1. `exists_compatibleCoefficientCompletionEmbedding` (module
   `Langlands.Galois.CoefficientIdentification`) gives a place `λ` of `K` above `ℓ` and a
   continuous `f : K_λ → ℚ̄_ℓ` with `f(x) = ιℓ(j(x))` on `K`.
2. `RightFrame.CMHarrisKottwitzRegularMiddleDegreeStatement` (Kottwitz 1992, Theorem 1,
   printed p. 657, in the middle degree for a regular highest weight, p. 658), applied with
   `D.IsDivision`, the condition on `n`, and the irreducibility, regularity, admissibility
   and irreducibility over `K̄` supplied by `IsClozelSimilitudeTransfer`, gives an integer
   `a` and a finite set `S` of primes with two clauses: for every coefficient place, under
   the fixed-vector comparisons in all degrees, `a ≠ 0` exactly when the middle-degree
   Hecke multiplicity space is nonzero; and, if `a ≠ 0`, the chart clause at the primes
   outside `S` used in step 4.
3. Nonvanishing (Kottwitz's Theorem 1(a), where for a regular highest weight only the
   middle degree can be nonzero, p. 658). `CMHarrisLambdaLevelComparisonsStatement` at
   the place `λ` of step 1 (`A` is a division algebra and `π_f` is admissible) gives the
   fixed-vector comparison in every degree `i` (`hfix`), and the continuity (`hcont`) and
   the finiteness (`levelFinite(n − 1)`) in degree `n − 1`. The occurrence hypothesis,
   applied at `ℓ`, the given instances and `λ` with the comparison `hfix (n − 1)`, says
   that the Hecke multiplicity space in degree `n − 1` is nonzero. Under `hfix`, the
   nonvanishing equivalence of step 2 then gives `a ≠ 0`.
4. Euler polynomials (Kottwitz's Theorem 1(b), which assumes `a ≠ 0`). Let `T` be the
   finite set of rational primes consisting of `S`, `ℓ`, the set of the transfer, the set
   of `HarrisMiddleDegreeGoodPrimesStatement`, and the residue characteristics of the
   finitely many places in `s.exceptional`. Let `p₀ ∉ T`. The good-primes statement gives
   that `F` is unramified at `p₀`, a chart whose level is the `p₀`-component of `U`, and
   a factorization `π_f ≅ π_{p₀} ⊗ π^{p₀}`. With `a ≠ 0` from step 3, the chart clause of
   step 2 applies: `π_{p₀}` is spherical, and for every `θ : ℂ → ℚ̄_{p₀}` and every
   right-frame Kottwitz polynomial `P` of `π_{p₀}`, given `hfix`, `hcont` and
   `levelFinite(n − 1)` from step 3 (and `ℓ ≠ p₀`), the middle-degree Hecke multiplicity
   space `W_λ` (`cmHarrisLambdaHeckeMultiplicityObjects` in degree `n − 1`) is unramified
   at `v_θ` with Euler polynomial the reverse of `P^{|a|}`. The place `v_θ` lies above
   `p₀`, hence is not in `s.exceptional`, so the guard of the transfer's matching clause
   holds: a right-frame Kottwitz polynomial `P` of `π_{p₀}` exists, and for every
   uniformizer `ϖ` at `v_θ` the roots of `j(P)` are `q_{v_θ}^{(n−1)/2} μ_{v_θ}(ϖ) tᵢ`,
   the `tᵢ` the eigenvalues of `s` at `v_θ`. These `n` roots are nonzero (the eigenvalues
   of a spectrum are units of `ℂ`), so `P` has degree `n` and nonzero constant term, and
   the reverse of `P^{|a|}` has degree `|a| n`. The Euler polynomial `det(1 − Frob X)` of
   `W_λ` at `v_θ` has degree `dim W_λ`, since Frobenius is invertible; so
   `dim W_λ = |a| n`.
5. Every place `w` of `F` above `p₀` is `v_θ` for some `θ`, since every embedding of `F` into
   `ℚ̄_{p₀}` extends to an isomorphism `ℂ ≅ ℚ̄_{p₀}`. So at every place `w` of `F` above a
   prime outside `T` (all but finitely many places), `w ∉ s.exceptional` and `W_λ` has
   Euler polynomial `rev(P^{|a|})`, where the roots of `j(P)` are `q_w^{(n−1)/2} μ_w(ϖ) tᵢ`
   for every uniformizer `ϖ` at `w`.
6. The avatar. The Library theorem `algebraicHeckeCharacterAvatar` applied to the CM field
   `F` and `μ` gives a number field `L'` with `ι' : L' → ℂ`, a finite set `S'` of places of
   `F`, values `a'_w ∈ L'^×` and characters `ψ_{λ'}` for every finite place `λ'` of `L'`
   (`IsUniformHeckeAvatar`): for `w ∉ S'` there is a uniformizer `ϖ_w` at `w` with
   `μ_w(ϖ_w) = ι'(a'_w)`, and for `λ'` of residue characteristic different from that of
   `w`, `ψ_{λ'}` is unramified at `w` with geometric Frobenius value `a'_w` in `L'_{λ'}`.
   `exists_compatibleCoefficientCompletionEmbedding`, applied to `ι'` and the same `ιℓ`,
   gives a place `λ'` of `L'` above `ℓ` and a continuous `f' : L'_{λ'} → ℚ̄_ℓ` with
   `f'(x) = ιℓ(ι'(x))` on `L'`. Then `f' ∘ ψ_{λ'}` is a continuous character with values
   in `ℚ̄_ℓ^×`, unramified at every `w ∉ S'` not above `ℓ`, with geometric Frobenius value
   `ιℓ(μ_w(ϖ_w))`.
7. Let `R` be the extension of the coefficients of `W_λ` along `f`, twisted by the inverse
   of `f' ∘ ψ_{λ'}` (and lifted to the universe `uV`). It is continuous of dimension
   `|a| n`. At every place `w` above a prime outside `T`, `w ∉ S'`, apply the root formula
   of step 5 with the avatar's uniformizer `ϖ = ϖ_w`: the geometric Frobenius eigenvalues
   of `W_λ ⊗_f ℚ̄_ℓ` at `w` are `ιℓ(q_w^{(n−1)/2} μ_w(ϖ_w) tᵢ)`, each with multiplicity
   `|a|`, so those of `R` are `ιℓ(q_w^{(n−1)/2} tᵢ)`. This is
   `IsClozelAssociatedAt c ιℓ R |a|` with `s' = s`, at the cofinitely many places just
   described.

This is the end of Clozel's proof of Théorème 5.3 (printed pp. 141–142) and its CM analogue
Théorème 5.7 (§5.3, printed pp. 142–144): Kottwitz's theorem in the middle degree gives
`P(Frob_w, W^{n−1}) = P(τ_p, E_w)^a`, and the compatible system is the middle-degree
multiplicity space twisted by an abelian character.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), 97–145: the end of the proof of
  Théorème 5.3, printed pp. 141–142, and §5.3 (Théorème 5.7), printed pp. 142–144.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665: printed p. 655 (the multiplicity spaces
  `W^i(π_f) = Hom_{H_K}(π_f^K, H^i(S_K, F))` for an admissible representation `π_f` on an
  `L`-vector space which remains irreducible over the algebraic closure `L̄`, and their
  Galois action) and pp. 655–656 (the conditions (a)–(c) on the primes outside
  `S_bad`); printed p. 657 (`π_f = π^p ⊗ π_p` and Theorem 1: (a) `a(π_f) ≠ 0` if and only if some
  `W^i(π_f)` is nonzero, (b) assumes `a(π_f) ≠ 0` and gives the Frobenius formula) and
  p. 658 (the regular case:
  only the middle degree survives).
- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura
  Varieties*, Annals of Mathematics Studies 151 (2001), III.2, printed pp. 96–97: the
  cohomology at level `U` is the `U`-invariants of the cohomology of the tower, which is an
  admissible/continuous `G(A^∞) × Gal(F̄/F)`-module.
- D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure
  Math. 33, part 1 (1979), 179–183: Theorem 1, printed pp. 179–180 (a smooth irreducible
  admissible complex representation of a product `G₁ × G₂` of locally compact totally
  disconnected groups is a tensor product `π₁ ⊗ π₂`; the proof uses the normalized
  idempotents of compact open subgroups, p. 179, and finite-dimensional irreducible Hecke
  modules, p. 180), used in the argument for the factorization of `π_f`.
