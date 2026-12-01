import Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdmissibleStatement
import Langlands.Galois.HarrisEvenGeometricMultiplicityStatement

/-! # The middle-degree Galois representation of Clozel's transfer

Three statements on the division datum `D` and the Harris charts `C` of the right-frame
Kottwitz statements, for the geometric endpoint of Harris's Theorem 1.2 with
multiplicity:

* `CMHarrisLambdaLevelComparisonsStatement`: the fixed-vector comparison, the continuity
  of the Galois action on the level cohomology and the finite dimensionality of the
  Hecke multiplicity spaces, in every degree, for an admissible `π_f`; with
  `CMHarrisLambdaLevelComparisonsReductionStatement`, which derives them from the
  published `CMHarrisLambdaTowerAdmissibleContinuousStatement`;
* `HarrisMiddleDegreeGoodPrimesStatement`: at almost every prime `p₀` the CM field is
  unramified, the `p₀`-component of a level is the level of a standard unramified chart,
  and an admissible, absolutely irreducible `π_f` is a tensor product of a
  representation of `G(ℚ_{p₀})` and one of `G(A_f^{p₀})`;
* `HarrisMiddleDegreeGaloisStatement`: the output of Clozel's transfer which occurs in
  the middle degree gives, for every prime `ℓ` and `ℂ ≅ ℚ̄_ℓ`, a representation of
  `Gal(F̄/F)` in Clozel's arithmetic normalization with a positive multiplicity.

None of them is proved here. See `HarrisMiddleDegreeGaloisStatement.md`.
-/

noncomputable section

universe wS wR uV

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints)
open Langlands.Automorphic Langlands.Unramified
open Langlands.GaloisRepresentation (Objects)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

/-- **Good primes for a level and a finite representation.** For every small level `U`
and every representation `π_f` of the finite adelic points of the similitude group over
a number field `K`, admissible and irreducible after extension to `K̄`, there is a finite
set `S₂` of primes such that at every prime `p₀ ∉ S₂`: the CM field `F` is unramified at
`p₀`; there is a standard unramified chart at `p₀` whose level is the `p₀`-component of
`U` (`U = K_{p₀} × K^{p₀}`); and `π_f ≅ π_{p₀} ⊗ π^{p₀}` for a smooth representation
`π_{p₀}` of `G(ℚ_{p₀})` and a representation `π^{p₀}` of `G(A_f^{p₀})` over `K`. The
statement is not proved here. -/
def HarrisMiddleDegreeGoodPrimesStatement : Prop :=
  ∀ (U : SmallCMLevel D) {K : Type} [Field K] [NumberField K]
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V),
    Langlands.IsAdmissible πf →
    Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf) →
    ∃ S₂ : Finset ℕ, ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S₂ →
      KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F ∧
      ∃ ch : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) (r + 1),
        (∃ Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀),
          (inverseOpposite U.obj).subgroup.map
              (D.rationalInvolution.finiteAdelicPointsSplit p₀
                (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
            (ch.level.comap (D.rationalInvolution.dividingLocalMap p₀
              ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
              Kaway) ∧
        ∃ πp : SmoothRep.{0, 0, 0} K
            (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)),
          ∃ πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀),
            Nonempty (πf.Equiv (Representation.tprod
              (πp.representation.comp
                (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
              (πaway.ρ.comp ((MonoidHom.snd _ _).comp
                (D.rationalInvolution.finiteAdelicPointsSplit p₀
                  (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))))

variable
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "levelSheaf(" K ", " ℓ ", " U' ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U')
      (HarrisCoefficientIntegers K ℓ)

section Level

variable {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

set_option hygiene false in
local notation "τλ" =>
  (Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf

/-- **The level comparisons of the `λ`-adic tower** at the small level `U`, for the
coefficient system `ρ`: if the algebra is a division algebra, then for every
representation `π_f` of the finite adelic points over `K` which is admissible, every
prime `ℓ`, every choice of the derived-category instances and every place `λ` of `K`
above `ℓ`, in every degree `i`:

* the fixed-vector comparison `CMHarrisLambdaTowerFixedVectorComparison` holds;
* the action of `Gal(F̄/F)` on the level cohomology `H^i(S_U ×_F F̄, W)_λ` is continuous
  (`CMHarrisLambdaCohomologyContinuous`);
* the Hecke multiplicity space `Hom_{H(U)}((π_f ⊗ K_λ)^U, H^i(S, W)_λ^U)` is
  finite-dimensional over `K_λ`.

The statement is not proved here. -/
def CMHarrisLambdaLevelComparisonsStatement : Prop :=
  (∀ a : A, a ≠ 0 → IsUnit a) →
  ∀ {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V),
    Langlands.IsAdmissible πf →
    ∀ (ℓ : Global.FinitePlace ℚ) [∀ U' : SmallCMLevel D, HasDerivedCategory.{wS}
        (levelSheaf(K, ℓ, U'))]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (i : ℕ),
      CMHarrisLambdaTowerFixedVectorComparison D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam i ∧
      CMHarrisLambdaCohomologyContinuous D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ ℓ existence geometry (hRigid U)
        lam i ∧
      Module.Finite (FiniteCompletion K lam.1)
        (fixedVectors (τλ) (inverseOpposite U.obj).subgroup →ₗ[
          Langlands.Shimura.LevelHecke.LevelHeckeAlgebra (FiniteCompletion K lam.1)
            (inverseOpposite U.obj).subgroup]
          fixedVectors (cmHarrisLambdaTowerExtendScalars D C preservation composition
            unitCoherence associativity comparison symmetry stability square universality
            dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence
            geometry hRigid lam i (FiniteCompletion K lam.1)).V.representation
            (inverseOpposite U.obj).subgroup)

/-- The fixed-vector comparison, admissibility and continuity of the tower
(`CMHarrisLambdaTowerAdmissibleContinuousStatement`, Harris–Taylor 2001, III.2) give
the level comparisons: the comparison isomorphism carries the continuity of the Galois
action on the fixed vectors of the tower to the level cohomology, and the Hecke
multiplicity space is a space of linear maps between finite-dimensional spaces of fixed
vectors. -/
def CMHarrisLambdaLevelComparisonsReductionStatement : Prop :=
  (∀ (ℓ : Global.FinitePlace ℚ) [∀ U' : SmallCMLevel D, HasDerivedCategory.{wS}
      (levelSheaf(K, ℓ, U'))]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (i : ℕ),
    CMHarrisLambdaTowerAdmissibleContinuousStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
      hRigid lam i) →
  CMHarrisLambdaLevelComparisonsStatement.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
    ρ U

end Level

/-- **The middle-degree Galois representation of Clozel's transfer** (Clozel 1991,
Théorème 5.3 and §5.3, printed pp. 141–144, with Kottwitz 1992, Theorem 1 in the middle
degree): let `D` be a division algebra and suppose `3 ≤ n` or the totally real field has
a real place other than the distinguished one (`n = r + 1`). Let `c` be a cuspidal class
of `GL_n` over `F`, and let `π_f`, `ρ` over a number field `K` with `j : K → ℂ` and the
small level `U` be an output of Clozel's transfer for `c`
(`IsClozelSimilitudeTransfer`) whose `π_f` occurs in the middle degree
(`CMHarrisMiddleDegreeOccurs`), the derived-category instances being given for every
prime. Then for every prime `ℓ` and every isomorphism `ιℓ : ℂ ≅ ℚ̄_ℓ` there are `a ≥ 1`
and a continuous representation `R` of `Gal(F̄/F)` over `ℚ̄_ℓ` of dimension `a n`
associated with `c` in Clozel's arithmetic normalization with multiplicity `a`
(`IsClozelAssociatedAt`). The statement is not proved here. -/
def HarrisMiddleDegreeGaloisStatement : Prop :=
  ∀ [CompactSpace (AdeleQuotient F)],
  D.IsDivision →
  (3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished) →
  ∀ (c : CuspidalOperatorRealization.IsoClass F r)
    {K : Type} [Field K] [NumberField K] (j : K →+* ℂ)
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
    (U : SmallCMLevel D),
    IsClozelSimilitudeTransfer D C c j πf ρ U →
    ∀ (_ : ∀ (ℓ : Global.FinitePlace ℚ) (U' : SmallCMLevel D),
        HasDerivedCategory.{wS} (levelSheaf(K, ℓ, U')))
      (_ : ∀ ℓ : Global.FinitePlace ℚ,
        HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))),
    CMHarrisMiddleDegreeOccurs.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid ρ πf U →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ιℓ : ℂ ≃+* PadicAlgCl ℓ),
      ∃ (a : ℕ) (R : Objects.{0, 0, uV} F (PadicAlgCl ℓ)),
        0 < a ∧ R.val.rank = a * (r + 1) ∧
          CuspidalOperatorRealization.IsoClass.IsClozelAssociatedAt.{0, 0, uV, 0}
            c ιℓ.toRingHom R a

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
