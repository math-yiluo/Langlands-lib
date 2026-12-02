import Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderGeneralPositionStatement
import Langlands.Global.AdelicTruncatedInnerProductPolyExpStatement
import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement
import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.Global.AdelicSquareIntegrableConstantTermExponentSigns
import Langlands.Global.CuspidalTestExpansion.PieceSeriesExponent

/-! # The main part and the remainder of the constant terms of Eisenstein series

Lapid (2011, §6, pp.321–323) splits the constant term along a standard parabolic `Q` of an
Eisenstein series `E_P(φ, λ)` induced from a square-integrable form, at an imaginary parameter
`λ`, as `M_Q(φ, λ) + ℰ_Q(φ, λ)` (formula (12)). The main part `M_Q` is the sum of the relative
Eisenstein series `E^Q_{Q_w}(M(w, λ)φ, wλ)` over the Weyl elements `w ∈ Ω(P; Q)` with
`w M_P w⁻¹ ⊆ M_Q`, and the exponents of the remainder `ℰ_Q` come from the other Bruhat cells
(formula (13)). Lemma 6 gives the signs of the transported exponents, and Corollary 2 bounds the
number and the size of the exponents of both parts uniformly in `λ`.

* `SquareIntegrableBruhatExponentSignsStatement`: Lapid's Lemma 6, for one Bruhat cell.
* `EisensteinConstantTermPartsStatement`: Lapid's (12), (13) and Corollary 2, for the Eisenstein
  families of `LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces Langlands.Aubert.General.RationalPointFamily
  StandardParabolicFamily

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

/-- **Lapid 2011, Lemma 6 (p.322), for one Bruhat cell.** Let `P = P_I` and `Q` be standard
parabolics, `w ∈ _QΩ_P` a minimal representative of a double coset `W_Q w W_P` (an index of the
standard Bruhat data `b`), `P_w ⊆ P` and `Q_w ⊆ Q` the standard parabolics of the cell (with
Levi factors `M_P ∩ w⁻¹ M_Q w` and `w M_P w⁻¹ ∩ M_Q`), `φ ∈ 𝒜²_P` a square-integrable form and
`μ` a normalized exponent of the constant term `φ_{P_w}` (an element of a decomposition into
generalized eigenfunctions with nonzero component). Let `ξ = Re wμ ∈ 𝔞_{Q_w}^*` be the real part
of the parameter of `Q_w` obtained from `μ` by the Weyl conjugation of the cell. Then the
restriction of `ξ` to the split component `A_{Q_w}` is `∑ y_α α` over the simple roots `α ∉ Δ_0^{Q_w}`,
with

* `y_α ≤ 0` for every `α` (this coefficient is `Re⟨wμ, ϖ_α^∨⟩`);
* `y_α = 0` if and only if `wβ` lies in the `ℤ`-span of `Δ_0 ∖ {α}` for every `β ∈ Δ_0^P`
  (that is, `ϖ_α^∨ ∈ w 𝔞_P`);
* if `ξ = 0`, then the cell has full source, `P_w = P` (that is, `w ∈ Ω(P; Q)`). -/
def SquareIntegrableBruhatExponentSignsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (K : Subgroup (AdelicGroupPoints F G)),
    IsMaximalCompactSubgroup F G K →
    (∀ J, IsMaximalCompactSubgroup F (fam.M J)
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) →
    ∀ (hKmin : IsIwasawaCompact (fam.p fam.bot) K)
      {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
    ∀ (I Q : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
      IsSquareIntegrableInducedForm K hKmin.isCompact rho hsmooth
        (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
    ∀ (b : StandardBruhatConstantTermData fam I Q) (w : b.Index)
      [Fintype (fam.OmittedLeviSimpleRoot fam.top (b.targetIndex w))]
      (s : Finset (ComplexCharacterParameter F (fam.P (b.sourceIndex w))))
      (c : ComplexCharacterParameter F (fam.P (b.sourceIndex w)) → AdelicGroupPoints F G → ℂ),
      fam.IsAutomorphicExponentDecomposition hsmooth (K.comap (ofInfinite F G).toMonoidHom)
        rho (b.sourceIndex w) (fam.constantTerm (b.sourceIndex w) φ) s c →
      ∀ mu ∈ s, c mu ≠ 0 →
        let ξ := parameterRealPart F (fam.P (b.targetIndex w))
          (weylParameter (fam.l (b.sourceIndex w)) (b.piece w).conjugation
            (b.targetLeviRetraction w) mu)
        let restrict :=
          rationalCharacterRestrictReal (CommGroupScheme.groupHom (fam.f (b.targetIndex w)))
        ∃ y : fam.OmittedLeviSimpleRoot fam.top (b.targetIndex w) → ℝ,
          (∀ α, y α ≤ 0) ∧
          restrict (fam.chamberEmbedding (b.targetIndex w) ξ) =
            restrict (∑ α, y α ⊗ₜ[ℤ] α.val.val) ∧
          (∀ α, y α = 0 ↔ ∀ β ∈ I.val,
            schemeWeylCharacterAction fam.i w.val β ∈
              AddSubgroup.closure (simpleRelativeRoots fam.i fam.ν \ {α.val.val})) ∧
          (ξ = 0 → b.sourceIndex w = I)

/-- **Lapid 2011, (12), (13) and Corollary 2 (pp.322–323), for Eisenstein families.**

Fix the group data and the canonical standard parabolic family `𝓕`. Let `K` be a maximal compact
subgroup of `G(𝔸)` with the Iwasawa property for every standard parabolic and with maximal
compact Levi pullbacks, and take, with the binders of
`LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement` for one side, the family
`E(λ) = ∑_l b_l(λ) E_P(v_l, λ)` of a standard parabolic `P = P_J` (square-integrable `v_l`,
entire `b_l`, `E` meromorphic with domain of holomorphy `DE`) and, for every standard `P_S`, a
finite type `Ω S` of rational points `w_t = w S t` with Levi maps `cw S t`
(`IsWeylConjugation`: `w_t M_P w_t⁻¹ = M_S`) whose parameter maps `λ ↦ w_t λ` (`wpar S t`) are
distinct and exhaust `weylParameterSet`, together with the expansion
`∑_l b_l(λ) M(w_t, λ) v_l = ∑_a coeff S t a λ · ψ S t a` with square-integrable `ψ S t a` and
coefficients meromorphic with domain of holomorphy `DM`.

The point `w_t` need not normalize `T` or be reduced. Its parameter map and its operator
`M(w_t, λ)` are those of a unique Weyl element `ŵ_t` with `ŵ_t Δ_0^P = Δ_0^S`: right
multiplication by a rational point of `M_P` makes `w_t` normalize `T`, which changes neither, and
`ŵ_t` is the element of minimal length in the coset of its Weyl class modulo `W_P`. Call
`t ∈ Ω S` reduced for `Q = P_SQ ⊇ P_S` when `⟨Re w_t λ', α^∨⟩ > 0` for all `α ∈ SQ ∖ S` and all
`λ'` with `Re λ'` in the open positive chamber. This depends only on the parameter map, and says
that `ŵ_t⁻¹ α > 0` for all `α ∈ SQ`, that is, `ŵ_t` is minimal in `W_Q ŵ_t`. So the pairs
`(S, t)` with `S ⊆ SQ` and `t` reduced for `Q` correspond, by `t ↦ ŵ_t`, to the elements of
`Ω(P; Q)`, with `Q_{ŵ_t} = P_S`.

Then there are a bound `kb`, finite sets `AM`, `AE` of real linear forms `∑_{α ∈ Δ_0} y_α α`
on `𝔞_0 = V T` with all `y_α ≤ 0` and `0 ∉ AE`, a Hermitian norm on
`𝔞_{0,ℂ}^* = X^*(T) ⊗ ℂ` (the norm of `EuclideanSpace ℂ (Fin m)` transported by a linear
isomorphism `e0`), standard Bruhat data `bruhat R` for every pair `(P, R)`, and functions
`Erel SQ S t a` with the following properties. The spaces `𝔞_{P_S,ℂ}^*` embed in
`𝔞_{0,ℂ}^*` by restriction of characters to `T` (`parameterRestrict` along
`torusToParabolic`).

* For `P_S ⊆ Q = P_SQ`, `Erel SQ S t a` is the relative Eisenstein series `E^Q_{P_S}(ψ S t a, ·)`
  given by its meromorphic continuation, in the form of the conclusion of
  `RelativeEisensteinImaginaryContinuationStatement`: meromorphic in coordinates with a domain of
  holomorphy containing the imaginary axis, equal to the convergent relative series on an
  intrinsically regular region (for every presentation of `P_S` inside `Q`), and automorphic on
  `Q` at imaginary parameters. For `SQ = S` it is `ψ S t a` twisted by the parameter, at
  imaginary parameters.
* At every imaginary `λ = i x ∈ DE ∩ DM`, `E(λ)` is automorphic on `G`, and for every `Q = P_SQ`
  the main part
  `M_Q = ∑_{S ⊆ SQ} ∑_{t reduced for Q} ∑_a coeff S t a λ · Erel SQ S t a (w_t λ)` (formula (12))
  and the remainder `ℰ_Q = E(λ)_Q − M_Q` are automorphic on `Q`, and for every standard
  `R = P_S ⊆ Q` the constant terms of `M_Q` and `ℰ_Q` along `R` are sums of functions
  with generalized unnormalized exponents `ν_j` and polynomial degrees `d_j`
  (`HasPolynomialOrbit`) such that:
  - `∑_j (d_j + 1) ≤ kb` (Corollary 2: the exponents counted with multiplicity, and their
    degrees, are bounded by `kb`);
  - the real part `Re(ν_j − ρ_R)`, restricted to `T` and read as a linear form on `𝔞_0`, is a
    form `a` in `AM` for `M_Q` and in `AE` for `ℰ_Q`, and `a` is also the real part of
    `X ↦ ⟨ν_j − ρ_R, (X − X_G)_R⟩` (`truncatedInnerProductExponent` with `ρ_R`) (Corollary 2:
    finitely many real parts, in the closed negative cone, and nonzero for `ℰ_Q`);
  - `‖ν_j − ρ_R‖ ≤ ‖λ‖ + kb` for the Hermitian norm of `𝔞_{0,ℂ}^*`, both sides restricted to
    `T` (Corollary 2: the ball);
  - each exponent of `ℰ_Q` is a Bruhat label `[s(μ + λ)]_R` (formula (13)): `s` is a minimal
    representative of a double coset `W_R s W_P` with `s M_P s⁻¹ ⊄ M_Q` (some simple root of
    `M_P` is sent outside the root lattice of `M_Q`, so that the double coset `W_Q s W_P` does
    not meet `Ω(P; Q)`), and `μ` is a normalized exponent of the constant term of some `v_l`
    along the source parabolic `P_s` of the cell.

The data `kb`, `AM`, `AE`, `e0`, `bruhat` and `Erel` do not depend on `λ`. -/
def EisensteinConstantTermPartsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let idx : ArthurTruncation.StandardIndex hG hi ν → StandardIndex F G i ν := fun S =>
    ⟨S.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hα)⟩
  ∀ (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
  ∀ (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K),
    (∀ L : StandardIndex F G i ν, IsMaximalCompactSubgroup F (𝓕.M L)
      (K.comap (map F (𝓕.M L) G (𝓕.l L ≫ 𝓕.p L)).toMonoidHom)) →
  ∀ (D : RelativeRootReflectionData i),
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (π : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots),
    (∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Standard.leviToParabolic i ν S.roots ≫ π S = 𝟙 (Standard.leviScheme i ν S.roots)) →
  ∀ (J : ArthurTruncation.StandardIndex hG hi ν) (q : ℕ) (v : Fin q → AdelicGroupPoints F G → ℂ)
    (b : Fin q → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ)
    (E : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) →
      AdelicGroupPoints F G → ℂ)
    (DE : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
    (∀ l, IsSquareIntegrableInducedForm K (hK J).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν J.roots) (Standard.unipotentToParabolic i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) (v l)) →
    (∀ l, IsMeromorphicInCoordinatesOn (b l) Set.univ) →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      E lam g = ∑ l, b l lam * (hK J).eisensteinSeries (v l) lam g) →
  ∀ (Ω : ArthurTruncation.StandardIndex hG hi ν → Type)
    [∀ S : ArthurTruncation.StandardIndex hG hi ν, Fintype (Ω S)]
    (w : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S →
      (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
    (cw : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S →
      (Standard.leviScheme i ν S.roots ⟶ Standard.leviScheme i ν J.roots)),
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t,
      IsWeylConjugation (Standard.parabolicHom i ν J.roots)
        (Standard.leviToParabolic i ν J.roots) (Standard.parabolicHom i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) (w S t) (cw S t)) →
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, Function.Injective
      (fun t => weylParameter (Standard.leviToParabolic i ν J.roots) (cw S t) (π S))) →
    (∀ S : ArthurTruncation.StandardIndex hG hi ν,
      ∀ σ ∈ weylParameterSet (Standard.parabolicHom i ν J.roots)
        (Standard.leviToParabolic i ν J.roots) (Standard.parabolicHom i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) (π S),
      ∃ t, weylParameter (Standard.leviToParabolic i ν J.roots) (cw S t) (π S) = σ) →
  ∀ (k : ℕ)
    (ψ : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S → Fin k → AdelicGroupPoints F G → ℂ)
    (coeff : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S → Fin k →
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ)
    (DM : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a,
      IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (ψ S t a)) →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a,
      IsMeromorphicInCoordinatesOn (coeff S t a) DM) →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t, ∃ R : ℝ,
      ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      ∑ l, b l lam * (hK J).intertwiningOperator (hK S)
          (Standard.unipotentToParabolic i ν J.roots)
          (Standard.leviToParabolic i ν J.roots) (Standard.unipotentToParabolic i ν S.roots)
          (cw S t) (π S) (w S t) (v l) lam g =
        ∑ a, coeff S t a lam * ψ S t a g) →
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let Δ0 := simpleFinset ν hG hi
  let wpar (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) :
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) →ₗ[ℂ]
        ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots) :=
    weylParameter (Standard.leviToParabolic i ν J.roots) (cw S t) (π S)
  let IsReduced (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν)
      (t : Ω S) : Prop :=
    ∀ α ∈ SQ \ S.1, ∀ lam' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots),
      IsStandardRegularParameter D J.roots 0 lam' →
      0 < pair T (restrictToTorus F i ν S.roots (parameterRealPart F _ (wpar S t lam')))
        (corootVector D α)
  ∃ (kb : ℕ) (AM AE : Finset (V T →ₗ[ℝ] ℝ)),
    (∀ a ∈ AM ∪ AE, ∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧
      a = ∑ α ∈ Δ0, y α • eval T α) ∧
    0 ∉ AE ∧
  ∃ (m : ℕ) (e0 : ComplexCharacterParameter F T.toGrp ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m))
    (bruhat : ∀ R : StandardIndex F G i ν, StandardBruhatConstantTermData 𝓕 (idx J) R)
    (Erel : Finset (characterLattice T) → ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Ω S → Fin k → ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots) →
        AdelicGroupPoints F G → ℂ)
    (DR : Finset (characterLattice T) → ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Ω S → Fin k → Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots))),
    (∀ (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S)
        (a : Fin k) (hLJ : idx S ≤ 𝓕.finsetIndex SQ),
      Set.range (imaginaryParameter F (Standard.parabolicScheme i ν S.roots)) ⊆ DR SQ S t a ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun mu => Erel SQ S t a mu g) (DR SQ S t a)) ∧
      (∃ R : ℝ, ∀ mu : ComplexCharacterParameter F (𝓕.P (idx S)),
        (⟨⟨(𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).T,
            (𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).i,
            (𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).ν,
            (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ).val,
            (𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).f
              (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ)⟩,
          (𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).isCompatible
            (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ)⟩ :
          ParabolicRootPresentation
            ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).p
              (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ))
            ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).l
              (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ))
            ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).a
              (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ))).IsRegularParameter
            ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).isCompatible
              (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S)
                hLJ)).splitComponent.1.isSplitSubtorus.1
            𝓕.maximalSplit.isSplitSubtorus.1 R (𝓕.intrinsicNestedParameterEquiv hLJ mu) →
          ∀ np : NestedLeviParabolic 𝓕 (idx S) (𝓕.finsetIndex SQ),
            np.HasSummableRelativeSeries ((hK S).parameterTwist (ψ S t a) mu) ∧
            Erel SQ S t a mu = np.relativeEisensteinSeries ((hK S).parameterTwist (ψ S t a) mu)) ∧
      ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν S.roots),
        𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ)
          (Erel SQ S t a (imaginaryParameter F _ x))) ∧
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (a : Fin k)
        (x : RealCharacterParameter F (Standard.parabolicScheme i ν S.roots)),
      Erel S.1 S t a (imaginaryParameter F _ x) =
        (hK S).parameterTwist (ψ S t a) (imaginaryParameter F _ x)) ∧
    ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
      imaginaryParameter F _ x ∈ DE ∩ DM →
      let lam := imaginaryParameter F _ x
      𝓕.IsAutomorphicOn hsmooth Kinf rho 𝓕.top (E lam) ∧
      ∀ SQ ∈ Δ0.powerset,
        let φM : AdelicGroupPoints F G → ℂ :=
          ∑ S : ArthurTruncation.StandardIndex hG hi ν,
            ∑ t ∈ Finset.univ.filter (fun t : Ω S => S.1 ⊆ SQ ∧ IsReduced SQ S t),
              ∑ a, coeff S t a lam • Erel SQ S t a (wpar S t lam)
        let φE : AdelicGroupPoints F G → ℂ := 𝓕.constantTerm (𝓕.finsetIndex SQ) (E lam) - φM
        𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) φM ∧
        𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) φE ∧
        ∀ S : StandardIndex F G i ν, S ≤ 𝓕.finsetIndex SQ →
          letI := 𝓕.affineP S
          letI := 𝓕.finiteTypeP S
          (∃ (n : ℕ) (nu : Fin n → ComplexCharacterParameter F (𝓕.P S)) (deg : Fin n → ℕ)
              (f : Fin n → AdelicGroupPoints F G → ℂ),
            ∑ j, (deg j + 1) ≤ kb ∧
            (∀ j, 𝓕.HasPolynomialOrbit S (nu j) (deg j) (f j)) ∧
            𝓕.constantTerm S φM = ∑ j, f j ∧
            ∀ j, (∃ a ∈ AM, (∀ X : V T, pair T (restrictToTorus F i ν S.1
                  (parameterRealPart F (Standard.parabolicScheme i ν S.1)
                    (nu j - halfModulusParameter F (𝓕.P S)))) X = a X) ∧
                ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S (nu j)
                  (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
              ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
                  (nu j - halfModulusParameter F (𝓕.P S)))‖ ≤
                ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots) lam)‖ + kb) ∧
          (∃ (n : ℕ) (nu : Fin n → ComplexCharacterParameter F (𝓕.P S)) (deg : Fin n → ℕ)
              (f : Fin n → AdelicGroupPoints F G → ℂ),
            ∑ j, (deg j + 1) ≤ kb ∧
            (∀ j, 𝓕.HasPolynomialOrbit S (nu j) (deg j) (f j)) ∧
            𝓕.constantTerm S φE = ∑ j, f j ∧
            ∀ j, (∃ a ∈ AE, (∀ X : V T, pair T (restrictToTorus F i ν S.1
                  (parameterRealPart F (Standard.parabolicScheme i ν S.1)
                    (nu j - halfModulusParameter F (𝓕.P S)))) X = a X) ∧
                ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S (nu j)
                  (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
              ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
                  (nu j - halfModulusParameter F (𝓕.P S)))‖ ≤
                ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots) lam)‖ + kb ∧
              ∃ (s : (bruhat S).Index) (l : Fin q)
                (es : Finset (ComplexCharacterParameter F (𝓕.P ((bruhat S).sourceIndex s))))
                (ec : ComplexCharacterParameter F (𝓕.P ((bruhat S).sourceIndex s)) →
                  AdelicGroupPoints F G → ℂ),
                (∃ β ∈ J.roots, schemeWeylCharacterAction 𝓕.i s.val β ∉
                  AddSubgroup.closure (SQ : Set (characterLattice T))) ∧
                𝓕.IsAutomorphicExponentDecomposition hsmooth Kinf rho ((bruhat S).sourceIndex s)
                  (𝓕.constantTerm ((bruhat S).sourceIndex s) (v l)) es ec ∧
                ∃ mu ∈ es, ec mu ≠ 0 ∧
                  nu j = ((bruhat S).piece s).exponentSlope ((bruhat S).targetIndex_le s)
                      ((bruhat S).targetLeviRetraction s) lam +
                    ((bruhat S).piece s).exponentOffset ((bruhat S).targetIndex_le s)
                      ((bruhat S).targetLeviRetraction s)
                      (mu + halfModulusParameter F (𝓕.P ((bruhat S).sourceIndex s))))

end Langlands.Global
