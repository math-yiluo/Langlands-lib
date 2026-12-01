import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzTraceIdentityInputs
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularStatement

/-! # Kottwitz's trace identity without purity with the right-frame polynomial, from three inputs

The right-frame form of Kottwitz's Frobenius power-trace identity (5.5), with the spherical
support of §6, on the Harris CM tower at a fixed small level `U`: the chart clauses use the
right-frame Kottwitz polynomial `IsKottwitzFramePolynomial` of the ordinary Hecke component
`π_{p₀}`. The theorem `cmHarrisKottwitzTraceIdentity_of_inputs` derives
`RightFrame.CMHarrisKottwitzTraceIdentityStatement` from this input and the two
frame-independent inputs `CMHarrisKottwitzGoodReductionUnramifiedStatement` and
`CMHarrisKottwitzCohomologyDegreeBoundStatement`, passing from power traces to
characteristic rational functions as in (5.6). See `HarrisTaylorCMKottwitzTraceIdentityInputs.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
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
open Langlands.Shimura.IsotypicGaloisAction
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.GaloisRepresentation (chosenClosureEmbedding)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

/-- The prime number of a finite place of `ℚ`. -/
private theorem primesEquiv_rationalPrimePlace (p : ℕ) [Fact p.Prime] :
    ((Rat.HeightOneSpectrum.primesEquiv (rationalPrimePlace p) : Nat.Primes) : ℕ) = p := by
  unfold rationalPrimePlace
  exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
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

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

set_option hygiene false in
/-- Harris's CM-type section `Φ`. -/
local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "levelSheaf(" ℓ ", " U' ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U')
      (HarrisCoefficientIntegers K ℓ)

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" =>
  ∀ U' : SmallCMLevel D, HasDerivedCategory.{wS} (levelSheaf(ℓ, U'))

set_option hygiene false in
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

set_option hygiene false in
local notation "traceAt(" v ", " a' ", " P ")" =>
  CMHarrisKottwitzAtPlaceTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam πf v a' P

/-! ## The right-frame trace input -/

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (5.1)–(5.5) and the spherical support of §6**, without weights, on
the Harris CM tower at level `U`, with the right-frame Kottwitz polynomial at the chart
places. Under the hypotheses of `RightFrame.CMHarrisKottwitzTraceIdentityStatement` there
are `a : ℤ` and a finite set `S` of primes such that:

* for every coefficient place `λ` above `ℓ` and every finite set `T` of finite places of `ℚ`,
  there are a place `p ∉ T` of `ℚ` with `p ≠ ℓ`, a place `v` of `F` above `p` and a monic
  `P` of positive degree with nonzero constant term such that the power-trace identity
  `CMHarrisKottwitzAtPlaceTrace` holds at `v` with `a` and `P`;
* at every prime `p₀ ∉ S` where `F` is unramified, the level is a standard unramified chart
  level and `π_{p₀}` is a component of `π_f`: if `a ≠ 0` then `π_{p₀}` is spherical; for
  every right-frame Kottwitz polynomial `P` of `π_{p₀}` (`IsKottwitzFramePolynomial`) at
  `v = vθ` and every coefficient place above `ℓ ≠ p₀`, the power-trace identity holds at
  `vθ` with `a` and `P` ((5.5)); and if `π_{p₀}` is not spherical, the power-trace identity
  holds at `vθ` with `a` and `P = 1` (the traces vanish, (5.5)). -/
def CMHarrisKottwitzPowerTraceIdentityStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf)),
  ∃ (a : ℤ) (S : Finset ℕ),
    (∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (T : Finset (Global.FinitePlace ℚ)),
      ∃ (p : Global.FinitePlace ℚ) (v : FinitePlacesAbove F p), p ∉ T ∧ ℓ ≠ p ∧
        ∃ P : Polynomial K, P.Monic ∧ 0 < P.natDegree ∧ P.eval 0 ≠ 0 ∧ traceAt(v.1, a, P)) ∧
    ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S →
      KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
      ∀ c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n,
      (∃ Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀),
        (inverseOpposite U.obj).subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (c.level.comap (D.rationalInvolution.dividingLocalMap p₀
            ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
            Kaway) →
      ∀ πp : SmoothRep.{0, 0, 0} K (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)),
      (∃ πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀),
        Nonempty (πf.Equiv (Representation.tprod
          (πp.representation.comp
            (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
          (πaway.ρ.comp ((MonoidHom.snd _ _).comp
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))))) →
        (a ≠ 0 → c.IsSphericalIrreducible (AlgebraicClosure K) πp) ∧
        (∀ (θ : ℂ →+* PadicAlgCl p₀)
          (s : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K)) (P : Polynomial K),
          IsKottwitzFramePolynomial θ hΦ C.hodgeFunction
            (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C) c πp s P →
          ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ → traceAt(vθ, a, P)) ∧
        (¬ c.IsSphericalIrreducible (AlgebraicClosure K) πp →
          ∀ (θ : ℂ →+* PadicAlgCl p₀) (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
            traceAt(vθ, a, (1 : Polynomial K)))

/-! ## The reduction -/

set_option maxHeartbeats 4000000 in
/-- The two frame-independent inputs and the right-frame trace input give Kottwitz's trace
identity without purity with the right-frame polynomial,
`RightFrame.CMHarrisKottwitzTraceIdentityStatement`, for both derived-category universes. The
integer `a` is that of the trace input; the exceptional primes are those of the trace input
and the primes below the places of bad reduction. -/
theorem cmHarrisKottwitzTraceIdentity_of_inputs
    (hunr : CMHarrisKottwitzGoodReductionUnramifiedStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U)
    (hdeg : CMHarrisKottwitzCohomologyDegreeBoundStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U)
    (htr : CMHarrisKottwitzPowerTraceIdentityStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U) :
    CMHarrisKottwitzTraceIdentityStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  classical
  intro hdiv hn hρ V _ _ πf hadm hirr
  obtain ⟨S₀, hS₀⟩ := hunr hdiv hn
  obtain ⟨a, S, haux, hchart⟩ := @htr hdiv hn hρ V _ _ πf hadm hirr
  let f : Global.FinitePlace ℚ → ℕ :=
    fun w => ((Rat.HeightOneSpectrum.primesEquiv w : Nat.Primes) : ℕ)
  refine ⟨a, S ∪ S₀.image f, ?_, ?_⟩
  · intro ℓ hS hR lam
    refine ⟨?_, fun i hi hfix => ?_⟩
    · obtain ⟨p, v, hpT, hℓ, P, hPm, hPdeg, hP0, hPv⟩ := @haux ℓ hS hR lam S₀
      obtain ⟨j, H, hFrob, hid⟩ := cmHarrisKottwitz_traceIdentity_atPlace D C preservation
        composition unitCoherence associativity comparison symmetry stability square
        universality dualityNaturality polarizationStability compatibility h htor q ρ
        existence geometry hRigid U ℓ lam πf v.1 a P hPm hP0
        (fun i => @hS₀ p hpT v ℓ hS hR lam hℓ i.val) hPv
      exact ⟨p, v, hℓ, j, H, P, hPm, hPdeg, hFrob, hid⟩
    · exact subsingleton_cmHarrisHeckeMultiplicity_of_level D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
        hRigid U ℓ lam πf i hfix (@hdeg hdiv hn ℓ hS hR lam i hi)
  · intro p₀ hp₀ hp hunrF c hlevel πp hπp
    have hpS : p₀ ∉ S := fun hmem => hp (Finset.mem_union_left _ hmem)
    have hp₀S₀ : rationalPrimePlace p₀ ∉ S₀ := fun hmem =>
      hp (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hmem, primesEquiv_rationalPrimePlace p₀⟩))
    obtain ⟨hsph, hpolys, hnonsph⟩ := @hchart p₀ hp₀ hpS hunrF c hlevel πp hπp
    refine ⟨hsph, ?_, ?_⟩
    · intro θ s P hP ℓ hS hR lam hℓ
      exact cmHarrisKottwitz_traceIdentity_atPlace D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U ℓ lam πf
        vθ a P hP.monic_and_natDegree.1 hP.eval_zero_ne_zero
        (fun i => @hS₀ (rationalPrimePlace p₀) hp₀S₀ (harrisPlace p₀ θ (Φ C.distinguished))
          ℓ hS hR lam hℓ i.val)
        (@hpolys θ s P hP ℓ hS hR lam hℓ)
    · intro hns θ ℓ hS hR lam hℓ
      exact cmHarrisKottwitz_traceIdentity_atPlace D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U ℓ lam πf
        vθ a 1 Polynomial.monic_one (by simp)
        (fun i => @hS₀ (rationalPrimePlace p₀) hp₀S₀ (harrisPlace p₀ θ (Φ C.distinguished))
          ℓ hS hR lam hℓ i.val)
        (@hnonsph hns θ ℓ hS hR lam hℓ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
