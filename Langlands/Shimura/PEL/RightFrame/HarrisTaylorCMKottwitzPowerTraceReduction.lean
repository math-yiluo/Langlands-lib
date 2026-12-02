import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzPowerTraceReduction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceIdentityInputs

/-! # Kottwitz's right-frame power-trace identity from the case of nonzero fixed vectors

Kottwitz (1992) defines the integer `a(π_f)` and proves (5.5) for an irreducible admissible
`π_f` with nonzero vectors fixed by his level `K`. The proposition
`RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement` is the power-trace identity (5.5)
on the Harris CM tower at level `U` for such `π_f`, with the right-frame Kottwitz polynomial
`IsKottwitzFramePolynomial` of the ordinary Hecke component `π_{p₀}` at the places of the
unramified charts. The theorem
`RightFrame.cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace` derives
`RightFrame.CMHarrisKottwitzPowerTraceIdentityStatement` from it: without nonzero `U`-fixed
vectors the Hecke multiplicity spaces vanish and `a = 0` works, and with them `π_{p₀}` is
spherical at every chart prime, without purity. See
`HarrisTaylorCMKottwitzPowerTraceReduction.md` in this directory.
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

/-! ## The right-frame power-trace identity for representations with fixed vectors -/

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (5.1)–(5.5)**, without weights, on the Harris CM tower at level `U`,
for `π_f` with a nonzero vector fixed by the level of `U`, with the right-frame Kottwitz
polynomial at the chart places. Under the hypotheses of
`RightFrame.CMHarrisKottwitzPowerTraceIdentityStatement`, together with `π_f^U ≠ 0`, there
are an integer `a`, one witness for all places, coefficient places and derived-category
instances, and a finite set `S` of primes such that the following hold. Kottwitz's route
gives `a = |ker¹(ℚ, G)| · a(π_f)`, with the signed coefficient `a(π_f)` of (5.5) defined on
printed p. 657; the factor counts the copies of the canonical model in the moduli schemes of
the tower.

* for every coefficient place `λ` above `ℓ` and every finite set `T` of finite places of `ℚ`,
  there are a place `p ∉ T` of `ℚ` with `p ≠ ℓ`, a place `v` of `F` above `p` and a monic
  `P` of positive degree with nonzero constant term such that the power-trace identity
  `CMHarrisKottwitzAtPlaceTrace` holds at `v` with `a` and `P`;
* at every prime `p₀ ∉ S` where `F` is unramified, the level is a standard unramified chart
  level and `π_{p₀}` is a component of `π_f`: for every right-frame Kottwitz polynomial `P`
  of `π_{p₀}` (`IsKottwitzFramePolynomial`) at `v = vθ` and every coefficient place above
  `ℓ ≠ p₀`, the power-trace identity holds at `vθ` with `a` and `P` ((5.5)). -/
def CMHarrisKottwitzFixedVectorPowerTraceStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf))
    (_hfix : fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥),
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
        ∀ (θ : ℂ →+* PadicAlgCl p₀)
          (s : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K)) (P : Polynomial K),
          IsKottwitzFramePolynomial θ hΦ C.hodgeFunction
            (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C) c πp s P →
          ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ → traceAt(vθ, a, P)

/-! ## The reduction -/

set_option maxHeartbeats 1600000 in
/-- The right-frame power-trace identity for representations with nonzero fixed vectors at
the level of `U` gives `RightFrame.CMHarrisKottwitzPowerTraceIdentityStatement`. Without such
vectors, `a = 0` and `S = ∅` work, with zero models at every place. With them, `a` and `S` are
those of the hypothesis and `π_{p₀}` is spherical at every prime of the second clause
(`isSphericalIrreducible_of_fixedVectors_ne_bot`), so the non-spherical clause is vacuous. -/
theorem cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace
    (hfv : CMHarrisKottwitzFixedVectorPowerTraceStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U) :
    CMHarrisKottwitzPowerTraceIdentityStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  classical
  intro hdiv hn hρ V _ _ πf hadm hirr
  by_cases hU : fixedVectors πf (inverseOpposite U.obj).subgroup = ⊥
  · have hzero (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
        [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
        (lam : FinitePlacesAbove K ℓ) (v : Global.FinitePlace F) (P : Polynomial K) :
        traceAt(v, 0, P) :=
      cmHarrisKottwitzAtPlaceTrace_zero_of_fixedVectors_eq_bot D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
        hRigid U ℓ lam πf hU v P
    refine ⟨0, ∅, fun ℓ _ _ lam T => ?_, fun p₀ _ _ _ c _ πp _ => ?_⟩
    · have : Infinite (Global.FinitePlace ℚ) :=
        Rat.HeightOneSpectrum.primesEquiv.infinite_iff.2 inferInstance
      obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (insert ℓ T)
      have hdeg : 0 < (Polynomial.X - Polynomial.C (1 : K)).natDegree := by
        rw [natDegree_X_sub_C]
        exact one_pos
      have hev : (Polynomial.X - Polynomial.C (1 : K)).eval 0 ≠ 0 := by simp
      exact ⟨p, Classical.arbitrary _, fun hpT => hp (Finset.mem_insert_of_mem hpT),
        fun hℓ => hp (hℓ ▸ Finset.mem_insert_self ℓ T), Polynomial.X - Polynomial.C 1,
        monic_X_sub_C 1, hdeg, hev, hzero ℓ lam _ _⟩
    · exact ⟨fun h0 => absurd rfl h0, fun θ _ P _ ℓ _ _ lam _ => hzero ℓ lam _ _,
        fun _ θ ℓ _ _ lam _ => hzero ℓ lam _ _⟩
  · obtain ⟨a, S, haux, hchart⟩ := @hfv hdiv hn hρ V _ _ πf hadm hirr hU
    refine ⟨a, S, haux, fun p₀ hp₀ hpS hunrF c hlevel πp hπp => ?_⟩
    have hsph := isSphericalIrreducible_of_fixedVectors_ne_bot D U πf hirr hU p₀ hunrF c
      hlevel πp hπp
    exact ⟨fun _ => hsph, @hchart p₀ hp₀ hpS hunrF c hlevel πp hπp,
      fun hns => absurd hsph hns⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
