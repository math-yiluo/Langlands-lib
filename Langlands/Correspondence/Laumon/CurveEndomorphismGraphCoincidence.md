# Local terms of curve endomorphisms through coincidence classes of sections

Module `Langlands.Correspondence.Laumon.CurveEndomorphismGraphCoincidence`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.Correspondence.Laumon.CurveEndomorphismGraphPointLocalTerm`
and `Langlands.Correspondence.Laumon.SectionCoincidenceClass`, with the same `open` lines and the
same two removed instances (`CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`), and states three propositions in a
universe `u`. The module states these propositions and does not prove them.
[Lean source](CurveEndomorphismGraphCoincidence.lean)

The notation is that of `SectionCoincidenceClass.md`: `Lf^*`, `Rf^!`, `Rf_!`, `Rf_*` are
weil-conjectures' bounded constructible operations with coefficients `ℚ̄_ℓ` (the condensed ring
object `Profinite.padicAlgClRingObj ℓ` of `PadicAlgCl ℓ`, Mathlib's algebraic closure of `ℚ_ℓ`),
`ω_Y` is the dualizing complex and `D_Y = RHom(−, ω_Y)` the Verdier dual (`verdierDual`).

## The idea

Let `C` be a curve over `k` and `h` an endomorphism of `C`. The graph correspondence of `h` has
support `c = (𝟙, h) : C ⟶ C × C`, and both `c` and the diagonal `Δ = diag C` are sections of the
first projection `p₁ : C × C ⟶ C`. Weil-conjectures' fixed locus `F` of the graph correspondence
comes with a cartesian square `F.isPullback : IsPullback F.ι F.d c (diag C)`, so `F.F` is the
coincidence scheme of the two sections `c` and `Δ` of `p₁`. The first proposition says that the
class used to build the trace class of the graph correspondence (the mate of its coefficient map
read through external duality) is the class of the section `c` of `p₁` (`sectionClass`), up to an
isomorphism `ψ` that does not depend on `h`. Through weil-conjectures'
`Correspondence.traceClass_eq_supportedRestriction` the trace class then becomes the coincidence
section of `c` and `Δ` (`coincidenceSection`). The second proposition computes local terms of
coincidence sections of two sections of a smooth relative curve over a smooth curve: they are the
length of the coincidence scheme at the point times a factor that does not depend on the moving
section. Applied to `p₁ : C × C ⟶ C`, `τ = Δ` and `σ = c`, this is
`CurveEndomorphismGraphPointLocalTermProportionalStatement`; the third proposition records this
implication.

## Statements

**`GraphSupportedClassSectionClassStatement`.** For a prime `ℓ`, a field `k` of prime
characteristic `p ≠ ℓ` and a separated `k`-scheme of finite type `X` (an object of
`Over (Spec k)` that is locally of finite type, quasi-compact and separated), there is an
isomorphism

`ψ : Rp₁^! ℚ̄_ℓ,X ≅ ℚ̄_ℓ,X ⊠ D_X(ℚ̄_ℓ,X)`

in `Dᵇc(X × X)⟦ℚ̄_ℓ⟧` (`externalProduct ℓ 𝟙_ (verdierDual ℓ 𝟙_)`, `p₁ = prod.fst`) such that for
every endomorphism `h : X ⟶ X`, with `c = Correspondence.ofGraph 𝟙_ h v` the graph correspondence
of the unit `ℚ̄_ℓ,X` with `v` the inverse of the unit isomorphism `ℚ̄_ℓ ≅ Lh^* ℚ̄_ℓ`
(`Functor.Monoidal.εIso`), as in `CurveEndomorphismGraphPointLocalTermProportionalStatement`,

`c.mate ≫ c.verdierDualityIso.hom = sectionClass ℓ prod.fst c.support c.support_fst ≫ Rc^!(ψ)`

as morphisms `ℚ̄_ℓ,X ⟶ Rc^! (ℚ̄_ℓ ⊠ D_X ℚ̄_ℓ)`, where `c.support = (𝟙, h) : X ⟶ X × X` and
`c.support_fst : c.support ≫ prod.fst = 𝟙 X` makes it a section of `p₁`. Here `c.mate` is the
transpose `ℚ̄_ℓ,X ⟶ RHom(Lh^* ℚ̄_ℓ, R(𝟙)^! ℚ̄_ℓ)` of the coefficient map under the tensor–hom
adjunction and `c.verdierDualityIso` is weil-conjectures' external duality isomorphism
`RHom(Lh^* ℚ̄_ℓ, R(𝟙)^! ℚ̄_ℓ) ≅ Rc^!(ℚ̄_ℓ ⊠ D_X ℚ̄_ℓ)` (`Correspondence.mate`,
`Correspondence.verdierDualityIso`). The isomorphism `ψ` is chosen before `h`.

**`SectionCoincidenceLocalTermProportionalStatement`.** Let `ℓ` be a prime, `k` an algebraically
closed field of prime characteristic `p ≠ ℓ`, `S` a separated `k`-scheme of finite type that is
smooth of relative dimension `1` over `k` (`SmoothOfRelativeDimension 1 S.hom`), `X` a separated
`k`-scheme of finite type, `p : X ⟶ S` a morphism whose underlying morphism of schemes is smooth
of relative dimension `1`, `τ` a section of `p` (`τ ≫ p = 𝟙 S`),

`θ : Lτ^* Rp^! ℚ̄_ℓ,S ≅ ω_S`

an isomorphism in `Dᵇc(S)⟦ℚ̄_ℓ⟧`, and `x` a point of the underlying scheme of `S`. The statement
asserts that there is an endomorphism `c` of the unit of `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧` (the category of
`(point k).left`) with the following property. For

- every section `σ` of `p` (`hσ : σ ≫ p = 𝟙 S`),
- every separated `k`-scheme of finite type `D` with morphisms `i₁ i₂ : D ⟶ S` forming a
  cartesian square `sq : IsPullback i₁ i₂ σ τ` (so `D` is the coincidence scheme of `σ` and
  `τ`),
- every `B` over `Spec k` that is quasi-compact and proper, every `j : B ⟶ D` whose underlying
  morphism is an open and a closed immersion, and every point `b` of `B` such that every point
  of `B` equals `b` and `i₁` maps `j b` to `x`,

the local term along `j` of the coincidence section of `σ` and `τ` read through `θ` is

`(coincidenceSection p hσ sq θ.hom).localTerm j = (length_{𝒪_{B,b}} 𝒪_{B,b}).toNat • c`,

with the `ℕ∞`-valued `Module.length` of the local ring `B.left.presheaf.stalk b` over itself, read
in `ℕ` by `ENat.toNat` (`BorelMooreSection.localTerm` is the integral over `B` of the restriction
to `B`). The constant `c` is chosen after `ℓ`, `k`, `S`, `X`, `p`, `τ`, `θ` and `x`, and before
`σ`: it may depend on the relative curve, the fixed section, the identification `θ` and the point,
and not on the moving section `σ`.

Remarks on the hypotheses. As `B` is proper over `k` with a single point, it is the spectrum of an
Artinian local ring, so the length is finite. As `p` is separated, `σ` and `τ` are closed
immersions, and so are `i₁` and `i₂`; `D` is then a closed subscheme of `S`, and the hypotheses on
`B` say that `j b` is an isolated point of `D` lying over `x`, that is, near `x` the two sections
meet in finitely many points. A point `x` over which no such `B` exists makes the statement
vacuous for that `x`.

**`CurveEndomorphismGraphPointLocalTermCoincidenceReductionStatement`.** The implication

`GraphSupportedClassSectionClassStatement → SectionCoincidenceLocalTermProportionalStatement →
  CurveEndomorphismGraphPointLocalTermProportionalStatement`,

all three in the universe `u`.

## Why the reduction holds

Let `ℓ`, `k`, `C` and `x` be as in `CurveEndomorphismGraphPointLocalTermProportionalStatement`.
Take `ψ` from the first proposition for `X = C`. Apply the second proposition to `S = C`,
`X = C × C`, `p = p₁`, `τ = diag C`, the point `x` and

`θ : LΔ^* Rp₁^! ℚ̄_ℓ ≅ LΔ^*(ℚ̄_ℓ ⊠ D_C ℚ̄_ℓ) ≅ ℚ̄_ℓ ⊗ D_C ℚ̄_ℓ ≅ ω_C`,

`LΔ^* ψ`, weil-conjectures' `diagUpperStarExternalProductIso` and the evaluation
`ℚ̄_ℓ ⊗ RHom(ℚ̄_ℓ, ω_C) ⟶ ω_C`, an isomorphism because the internal hom out of the unit is the
identity in a closed monoidal category. The hypotheses hold: `C` is smooth of relative dimension
`1` over `k`, hence so is its base change `p₁ : C × C ⟶ C`, and `Δ` is a section of `p₁`. For an
endomorphism `h ≠ 𝟙` and the data `F`, `B`, `j`, `b` of the target statement, weil-conjectures'
`Correspondence.traceClass_eq_supportedRestriction` writes the trace class as

`ℚ̄_ℓ,F ≅ Lι^* ℚ̄_ℓ,C --Lι^*(c.mate ≫ c.verdierDualityIso.hom)--> Lι^* Rc^! P
  --F.supportedRestriction--> Rd^! LΔ^* P --F.supportedEvaluation--> ω_F`,

`P = ℚ̄_ℓ ⊠ D_C ℚ̄_ℓ`. By the first proposition the second arrow is `Lι^*(sectionClass ≫ Rc^! ψ)`.
The supported restriction is `coincidenceRestriction F.isPullback` (`SectionCoincidenceClass.md`),
which is natural in its argument, so `Lι^* Rc^! ψ` moves past it as `Rd^! LΔ^* ψ`; the supported
evaluation is `Rd^!` of `diagUpperStarExternalProductIso` and the evaluation, followed by
`dualizingComplexComp`. The composite is therefore `coincidenceSection p₁ c.support_fst
F.isPullback θ.hom`, and the second proposition, applied to the section `σ = c.support` and the
square `F.isPullback`, gives the local term `length 𝒪_{B,b} • c` with `c` independent of `h`.

## Why the first proposition holds

The first proposition is a compatibility between canonical isomorphisms and uses no geometry. By
the definitions of weil-conjectures, `c.mate ≫ c.verdierDualityIso.hom` is the transpose of the
coefficient map

`u : Lh^* ℚ̄_ℓ ≅ ℚ̄_ℓ ≅ R(𝟙)^! ℚ̄_ℓ`

read through `Lc^* Lp₂^* ≅ L(c ≫ p₂)^* = Lh^*` and `R(𝟙)^! = R(c ≫ p₁)^! ≅ Rc^! Rp₁^!`
(`Correspondence.traceClassSourceIso`), the exceptional internal hom exchange
`RHom(Lc^* M, Rc^! N) ≅ Rc^! RHom(M, N)` (`Correspondence.exceptionalHomIso`, built from the
projection formula) and `Rc^!` of the inverse of the Künneth–Verdier isomorphism
`κ : ℚ̄_ℓ ⊠ D_X ℚ̄_ℓ ≅ RHom(Lp₂^* ℚ̄_ℓ, Rp₁^! ℚ̄_ℓ)` (`kunnethVerdierMap`). Here
`M = Lp₂^* ℚ̄_ℓ` is a unit object. Take for `ψ` the composite

`Rp₁^! ℚ̄_ℓ ≅ RHom(ℚ̄_ℓ, Rp₁^! ℚ̄_ℓ) ≅ RHom(Lp₂^* ℚ̄_ℓ, Rp₁^! ℚ̄_ℓ) --κ⁻¹--> ℚ̄_ℓ ⊠ D_X ℚ̄_ℓ`.

The projection morphism `Rc_! T ⊗ ℚ̄_ℓ ⟶ Rc_!(T ⊗ Lc^* ℚ̄_ℓ)` is the unitor followed by the unit
isomorphism of `Lc^*` (weil-conjectures' `boundedConstructibleExceptionalProjection_unit`), so for
`M` the unit the exchange isomorphism is `RHom(ℚ̄_ℓ, Rc^! N) ≅ Rc^! N ≅ Rc^! RHom(ℚ̄_ℓ, N)`, and the
unit isomorphisms of `Lc^*`, `Lp₂^*` and `Lh^*` are compatible with the composition isomorphism
`Lc^* Lp₂^* ≅ Lh^*`. With these identifications both sides of the equation are the composite
`ℚ̄_ℓ ≅ R(𝟙)^! ℚ̄_ℓ ≅ Rc^! Rp₁^! ℚ̄_ℓ` (which is `sectionClass`) followed by `Rc^! ψ`. The
statement is internal to the Library: it relates weil-conjectures' construction of the trace
class to `sectionClass`, and no source states it in this form.

## Why the second proposition holds

The second proposition is a relative form, for coincidence classes of sections, of the
computation of SGA 5, Exposé III, (4.12.1) (printed pp. 111–112), which gives the local term of a
cohomological correspondence at an isolated fixed point as the intersection multiplicity of the
correspondence with the diagonal times the pairing of the fibres of the coefficient maps. In the
graph case above, the length of `𝒪_{B,b}` is the intersection multiplicity `(Γ_h · Δ)_{(x,x)}` on
the surface `C × C` (`CurveAutomorphismGraphPointLocalTerm.md`, section on the length of the local
ring as an intersection multiplicity, whose computation applies to an endomorphism `h ≠ 𝟙`), and
the coefficient maps are identities. No source states the proposition in this form; the
argument below derives it from the cohomology classes of divisors of SGA 4½, Cycle, which works
with coefficients `Λ = ℤ/n`, `n` invertible on the schemes considered (Cycle 2.1.1, printed
p. 138).

With coefficients `Λ`, let `x` be a closed point of `S` over which the coincidence scheme `D` has
an isolated point (as the image of the proper one-point `B` is closed, the point `x` in the
statement is closed; `k` being algebraically closed, it is a `k`-point).

1. *The section class is the class of the divisor `σ(S)`.* For `p` smooth of relative dimension
   `1`, the trace isomorphism `Rp^! Λ ≅ Λ(1)[2]` turns `sectionClass` into the fundamental class
   of `σ(S)` of Cycle 2.3.1 (printed p. 144), and since `σ(S)` is a divisor of `X` (a section of a
   smooth morphism of relative dimension `1` is a regular immersion of codimension `1`) this is
   the class `cl(σ(S)) ∈ H²_{σ(S)}(X, Λ(1))` of the divisor (Cycle, Définition 2.1.2, printed
   p. 138, and Lemme 2.3.6, printed p. 147).
2. *Restriction along `τ`.* The coincidence class is the restriction of `cl(σ(S))` along `τ`, a
   class supported on `D = τ^{-1}(σ(S))`. Near `x` the scheme `D` is finite and `S` is a regular
   curve, so there `τ^* σ(S) = D` is a Cartier divisor of `S`, and
   `τ^* cl(σ(S)) = cl(D)` (Cycle 2.1.1, printed p. 138).
3. *Multiplicity.* The local ring `𝒪_{S,x}` is a discrete valuation ring, so near `x` the divisor
   `D` is `m · [x]` with `m = length 𝒪_{D,x} = length 𝒪_{B,b}`. The class of a Cartier divisor is
   that of the `𝔾_m`-torsor of `𝒪(D)` trivialised off `D` (Cycle 2.1.1), and
   `𝒪(D + D') = 𝒪(D) ⊗ 𝒪(D')`, so the class is additive in the divisor: near `x`,
   `cl(D) = m · cl(x)`, where `cl(x)` generates `H²_x(S, Λ(1)) ≅ Λ` (Cycle, Proposition 2.1.4,
   printed p. 139; Cycle 2.1.5 normalises it by `Tr cl(x) = 1`).
4. *Local term.* The restriction of the coincidence section to `B` is the image of `m · cl(x)`
   under the identification `θ` and `Ri₂^! ω_S ≅ ω_D`. As `B` and the point `x` have the same
   underlying space, the group of Borel–Moore sections of `B` is that of the point `x`, and the
   image of `cl(x)` there, followed by the integral over `B`, is an element `c` of `Λ` that depends
   on `S`, `p`, `τ`, `θ` near `x` and the point `x`, and not on `σ`. Hence the local term is
   `m · c`.

The proposition is stated with weil-conjectures' `ℚ̄_ℓ` coefficients. The derivation above uses
the corresponding facts with coefficients `ℤ/ℓⁿ`, passing to `ℤ_ℓ = lim ℤ/ℓⁿ` and to `ℚ̄_ℓ` as in
`CurveEndomorphismGraphPointLocalTerm.md` (section on the source, passage to `ℤ_ℓ` and `ℚ̄_ℓ`);
the comparison between weil-conjectures' `ℚ̄_ℓ` operations and the étale operations with
coefficients `ℤ/ℓⁿ` that this requires is neither stated nor proved in this file. The proposition
asserts only proportionality, so the normalisations involved (the purity isomorphism, the
identification `θ`, a unit in such a comparison depending on `S`, `p`, `τ`, `θ` and `x`) are
absorbed by `c`.

## Declarations used

`CurveEndomorphismGraphPointLocalTermProportionalStatement` of
`Langlands.Correspondence.Laumon.CurveEndomorphismGraphPointLocalTerm`; `sectionClass` and
`coincidenceSection` of `Langlands.Correspondence.Laumon.SectionCoincidenceClass`;
weil-conjectures' `Correspondence.ofGraph`, `Correspondence.mate`,
`Correspondence.verdierDualityIso`, `Correspondence.support`, `Correspondence.support_fst`,
`BorelMooreSection.localTerm`, `externalProduct`, `verdierDual`, `dualizingComplex'`,
`boundedConstructibleUpperStar`, `boundedConstructibleUpperShriek`, `ProEtale.CondensedRing.point`
and `Profinite.padicAlgClRingObj`; Mathlib's `Functor.Monoidal.εIso`, `IsPullback`,
`SmoothOfRelativeDimension`, `IsProper`, `IsOpenImmersion`, `IsClosedImmersion`, `Module.length`
and `ENat.toNat`. The explanation also cites weil-conjectures' `Correspondence.FixedLocus`,
`Correspondence.FixedLocus.isPullback`, `Correspondence.FixedLocus.supportedRestriction`,
`Correspondence.FixedLocus.supportedEvaluation`, `Correspondence.traceClass_eq_supportedRestriction`,
`Correspondence.traceClassSourceIso`, `Correspondence.exceptionalHomIso`, `kunnethVerdierMap`,
`diagUpperStarExternalProductIso` and `boundedConstructibleExceptionalProjection_unit`.

## Literature

- SGA 5: A. Grothendieck et al., *Cohomologie ℓ-adique et fonctions L*, edited by L. Illusie,
  Lecture Notes in Mathematics 589, Springer (1977); Exposé III, 4.12 and (4.12.1) (printed
  pp. 111–112).
- SGA 4½: P. Deligne (with J. F. Boutot, A. Grothendieck, L. Illusie and J. L. Verdier),
  *Cohomologie étale*, Lecture Notes in Mathematics 569, Springer (1977); exposé *La classe de
  cohomologie associée à un cycle* (Cycle), by A. Grothendieck, written by P. Deligne: 2.1.1 and
  Définition 2.1.2 (printed p. 138), Proposition 2.1.4 and 2.1.5 (printed p. 139), 2.3.1 (printed
  p. 144), Lemme 2.3.6 (printed p. 147).
