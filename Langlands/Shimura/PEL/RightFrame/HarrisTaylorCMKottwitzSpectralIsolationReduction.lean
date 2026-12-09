import Langlands.Shimura.PEL.RightFrame.KottwitzSplitLevelHecke
import Langlands.Shimura.LevelHeckeSimpleSubquotient
import Langlands.Shimura.LevelHeckeIsolationTransfer
import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzEulerCharacteristic
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdmissibleProof

/-! # Kottwitz's spectral isolation from the Hecke model and the Euler characteristic

This module reduces Kottwitz's spectral isolation (1992, (5.4)) on the Harris CM tower,
`RightFrame.CMHarrisKottwitzSpectralIsolationStatement`, to the semisimple Hecke model of the
tower (`CMHarrisTowerSemisimpleHeckeModelStatement`) and the integrality of the
Euler–Poincaré characteristic of the `π_f`-multiplicity spaces
(`CMHarrisKottwitzEulerCharacteristicStatement`):

* `RightFrame.cmHarrisTowerFixedHeckeLocalTrace_eq_mul_finrank`: in each degree `i`,
  `tr(h_λ ∘ f | N^i_λ) = tr(f | π_{p₀}^{L_p}) · dim W^i(π_f)_λ`;
* `RightFrame.cmHarrisKottwitzSpectralIsolation_of_inputs`: the reduction.

See `HarrisTaylorCMKottwitzSpectralIsolationReduction.md`.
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
open Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints)
open Langlands.Cohomology (baseChangeRepresentation)
open Langlands.AlgebraicGeometry

/-- An alternating sum of `χ · d_i` with `∑ (-1)^i d_i = n a` is `n · a · χ`. -/
private theorem sum_alternating_mul_eq {R : Type*} [CommRing R] {N : ℕ} (t : Fin N → R)
    (d : Fin N → ℕ) (χ : R) (a : ℤ) (n : ℕ) (ht : ∀ i, t i = χ * (d i : R))
    (hd : ∑ i : Fin N, (-1 : ℤ) ^ i.val * (d i : ℤ) = (n : ℤ) * a) :
    ∑ i : Fin N, (-1 : R) ^ i.val * t i = (n : R) * ((a : R) * χ) := by
  have h := congrArg (Int.cast : ℤ → R) hd
  push_cast at h
  calc ∑ i : Fin N, (-1 : R) ^ i.val * t i
      = χ * ∑ i : Fin N, (-1 : R) ^ i.val * (d i : R) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [ht i]; ring
    _ = (n : R) * ((a : R) * χ) := by rw [h]; ring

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
local notation "levelSheaf(" ℓ ", " U' ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U')
      (HarrisCoefficientIntegers K ℓ)

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" =>
  ∀ U' : SmallCMLevel D, HasDerivedCategory.{wS} (levelSheaf(ℓ, U'))

set_option hygiene false in
/-- The ordinary level `K_U` of `U`. -/
local notation "KU" => (inverseOpposite U.obj).subgroup

set_option hygiene false in
/-- The tower `H^i(S, W)_λ` with its actions of `GG(A_f)` and `Gal(F̄/F)`. -/
local notation "tower(" i ")" => cmHarrisLambdaTowerCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
  lam i

set_option hygiene false in
/-- The tower `H^i(S, W)_λ ⊗_{K_λ} M`. -/
local notation "towerScalars(" i ", " M ")" => cmHarrisLambdaTowerExtendScalars D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i M

set_option hygiene false in
/-- The vectors `N^i_λ` of `H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by the ordinary level of `U`. -/
local notation "towerFixed(" i ")" =>
  fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU

set_option hygiene false in
/-- `π_f ⊗_K K_λ`. -/
local notation "τλ" =>
  (Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf

set_option hygiene false in
/-- The Hecke multiplicity space `W^i(π_f)_λ = Hom_{H(K_U)}((π_f ⊗_K K_λ)^{K_U}, N^i_λ)`. -/
local notation "heckeMultiplicity(" i ")" => cmHarrisLambdaTowerHeckeMultiplicity D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i (FiniteCompletion K lam.1) (τλ) U

set_option hygiene false in
local notation "localTrace(" i ", " s ", " c ", " hs ", " f ")" =>
  cmHarrisTowerFixedHeckeLocalTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c hs f

/-! ## The trace in one degree -/

section Degree

variable (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
  (lam : FinitePlacesAbove K ℓ)

local notation "Rλ" => FiniteCompletion K lam.1

/-- `tr(h_λ ∘ f | N^i_λ)` is the trace on `N^i_λ` of the image in the Hecke algebra over `K_λ`
of the product of `h = ∑_{g ∈ s} c(g) [K_U g K_U]` with the element of the Hecke algebra of
`K_U` over `K` given by the spherical function `f` (`KottwitzUnramified.globalizeRational`). -/
theorem cmHarrisTowerFixedHeckeLocalTrace_eq_trace (i : ℕ)
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K) {p₀ : ℕ} [Fact p₀.Prime]
    {Lp : Subgroup (D.rationalInvolution.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
    {Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀)}
    (hsplit : (inverseOpposite U.obj).subgroup.map
        (D.rationalInvolution.finiteAdelicPointsSplit p₀
          (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (D.rationalInvolution.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (f : LevelHeckeAlgebra ℚ Lp) :
    localTrace(i, s, c, hsplit, f) =
      LinearMap.trace Rλ (towerFixed(i))
        (DistribSMul.toLinearMap Rλ (towerFixed(i))
          (changeCoefficientRing KU (algebraMap K Rλ)
            (levelHeckeCombination (inverseOpposite U.obj) K s c *
              KottwitzUnramified.globalizeRational hsplit K f))) := by
  have : CharZero Rλ := charZero_of_injective_algebraMap (algebraMap K Rλ).injective
  unfold cmHarrisTowerFixedHeckeLocalTrace
  congr 1
  refine LinearMap.ext fun v => ?_
  rw [map_mul, changeCoefficientRing_levelHeckeCombination,
    KottwitzUnramified.changeCoefficientRing_globalizeRational, LinearMap.comp_apply,
    DistribSMul.toLinearMap_apply, DistribSMul.toLinearMap_apply, mul_smul,
    KottwitzUnramified.globalizeRational_smul]

set_option maxHeartbeats 1000000 in
/-- **The trace in one degree.** Assume every nonzero element of `A` is a unit and the
semisimple Hecke model of the tower. Let `π_f` be admissible, irreducible over `K̄`, with a
nonzero `K_U`-fixed vector, `h = ∑_{g ∈ s} c(g) [K_U g K_U]` an isolating Hecke function for
`π_f`, `p₀` a prime unramified in `F` with an unramified chart `c'` whose level `L_p` gives
`K_U = L_p × K^{p₀}`, and `π_f ≅ π_{p₀} ⊗ π^{p₀}`. Then for every spherical function `f` with
rational values, every coefficient place `λ` and every degree `i`,
`tr(h_λ ∘ f | N^i_λ) = tr(f | π_{p₀}^{L_p}) · dim_{K_λ} W^i(π_f)_λ`.

The spherical function acts on `π_f^{K_U}` by the scalar `tr(f | π_{p₀}^{L_p})`
(`KottwitzUnramified.splitLocalHeckeAction_eq_smul`, with the commutativity of the Hecke
algebra of the chart level over `K̄`). The image of `h` kills every simple Hecke submodule of
`N^i_λ` not isomorphic to `(π_f ⊗ K_λ)^{K_U}` (`LevelHecke.smul_eq_zero_of_isolating`, with the
isolation clause of the datum and the admissibility of the tower). Apply
`LevelHecke.trace_changeCoefficientRing_mul_eq_mul_finrank` to the model of degree `i`, with
`tr(h | π_f^{K_U}) = 1`. -/
theorem cmHarrisTowerFixedHeckeLocalTrace_eq_mul_finrank
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hmodel : CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U)
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (hadm : Langlands.IsAdmissible πf)
    (hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf))
    (hfix : fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥)
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K) (S₁ : Finset ℕ)
    (hiso : IsCMHarrisKottwitzIsolatingHeckeDatum.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U πf s c S₁)
    {p₀ : ℕ} [Fact p₀.Prime]
    (hunr : KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F)
    (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
    {Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀)}
    (hsplit : (inverseOpposite U.obj).subgroup.map
        (D.rationalInvolution.finiteAdelicPointsSplit p₀
          (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (πp : SmoothRep.{0, 0, 0} K (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)))
    (πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀))
    (e : πf.Equiv (Representation.tprod
      (πp.representation.comp
        (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
      (πaway.ρ.comp ((MonoidHom.snd _ _).comp
        (D.rationalInvolution.finiteAdelicPointsSplit p₀
          (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))))
    (f : LevelHeckeAlgebra ℚ c'.level) (i : ℕ) :
    localTrace(i, s, c, hsplit, f) =
      algebraMap K Rλ (KottwitzLocal.sphericalHeckeTrace πp.representation f) *
        (Module.finrank Rλ (heckeMultiplicity(i)).V : Rλ) := by
  have : CharZero Rλ := charZero_of_injective_algebraMap (algebraMap K Rλ).injective
  -- the model of degree `i`
  have hmodel' := hmodel hdiv
  beta_reduce at hmodel'
  obtain ⟨N₀, B, _, _, _, _, hBfin, hBss, -, hBcmp⟩ := hmodel'
  have := hBfin i
  have := hBss i
  obtain ⟨e₀, he₀⟩ := hBcmp ℓ lam i
  obtain ⟨eL, heL⟩ := heckeModelExtendScalars (k := K) (M := Rλ) (tower(i)) KU (B i) e₀ he₀
  have hST : IsScalarTower Rλ (LevelHeckeAlgebra Rλ KU) (towerFixed(i)) :=
    isScalarTower_fixedVectors_extendScalars (tower(i)) KU
  have hirr' : Representation.IsIrreducible
      (baseChangeRepresentation (AlgebraicClosure K) πf) := hirr
  -- the tower over `K_λ` is admissible
  have hadmT : Langlands.IsAdmissible (towerScalars(i, Rλ)).V.representation :=
    HeckeFactorization.isAdmissible_extendScalars (k := Rλ)
      (cmHarrisLambdaTowerAdmissibleContinuous D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam i
        hdiv).2.1
  -- `f` acts on `π_f^{K_U}` by `tr(f | π_{p₀}^{L_p})`
  have hy : ∀ v : fixedVectors πf KU, KottwitzUnramified.globalizeRational hsplit K f • v =
      KottwitzLocal.sphericalHeckeTrace πp.representation f • v := by
    intro v
    rw [KottwitzUnramified.globalizeRational_smul]
    exact KottwitzUnramified.splitLocalHeckeAction_eq_smul e hsplit (AlgebraicClosure K)
      (fun a b => KottwitzUnramified.unramifiedChartHeckeCommutative.{0, 0, 0, 0}
        D.toSecondKindInvolution n (rationalPrimePlace p₀) hunr c' (AlgebraicClosure K) a b)
      hadm hirr hfix f v
  -- the image of `h` kills the simple submodules of `N^i_λ` not isomorphic to `π_f^{K_U}`
  have hx : ∀ S : Submodule (LevelHeckeAlgebra Rλ KU) (towerFixed(i)),
      IsSimpleModule (LevelHeckeAlgebra Rλ KU) S →
      IsEmpty (fixedVectors (baseChangeRepresentation Rλ πf) KU ≃ₗ[LevelHeckeAlgebra Rλ KU] S) →
      ∀ v ∈ S, changeCoefficientRing KU (algebraMap K Rλ)
        (levelHeckeCombination (inverseOpposite U.obj) K s c) • v = 0 := by
    intro S hS hE v hv
    exact smul_eq_zero_of_isolating (inverseOpposite U.obj)
      (towerScalars(i, Rλ)).V.representation S hadmT (baseChangeRepresentation Rλ πf) _
      (fun V' _ _ τ' h1 h2 h3 h4 x => by
        rw [changeCoefficientRing_levelHeckeCombination]
        exact hiso.2.2 ℓ lam i Rλ τ' h1 h2 h3 h4 x) hE hv
  rw [cmHarrisTowerFixedHeckeLocalTrace_eq_trace]
  exact trace_changeCoefficientRing_mul_eq_mul_finrank (inverseOpposite U.obj) eL heL πf hadm
    hirr' hfix _ _ _ hiso.1 hy hx

end Degree

/-! ## The reduction -/

/-- **Kottwitz (1992), (5.4) with Lemma 4.2, from the Hecke model.** The semisimple Hecke model
of the tower and the integrality of the Euler–Poincaré characteristic of the
`π_f`-multiplicity spaces give `RightFrame.CMHarrisKottwitzSpectralIsolationStatement`, with
the integer `a` of `CMHarrisKottwitzEulerCharacteristicStatement` and the empty exceptional set:
by `cmHarrisTowerFixedHeckeLocalTrace_eq_mul_finrank`,
`∑_i (-1)^i tr(h_λ ∘ f | N^i_λ) = tr(f | π_{p₀}^{L_p}) · ∑_i (-1)^i dim W^i(π_f)_λ
= n · a · tr(f | π_{p₀}^{L_p})`. -/
theorem cmHarrisKottwitzSpectralIsolation_of_inputs
    (hmodel : CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U)
    (heuler : CMHarrisKottwitzEulerCharacteristicStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U) :
    CMHarrisKottwitzSpectralIsolationStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U := by
  intro hdiv hn hρ V _ _ πf hadm hirr hfix s c S₁ hiso
  obtain ⟨a, ha⟩ := heuler hdiv hn hρ πf hadm hirr hfix
  refine ⟨a, ∅, ?_⟩
  intro p₀ _ _ hunr c' Kaway hsplit πp πaway he f ℓ _ _ lam
  obtain ⟨e⟩ := he
  exact sum_alternating_mul_eq (fun i => localTrace(i.val, s, c, hsplit, f))
    (fun i => Module.finrank (FiniteCompletion K lam.1) (heckeMultiplicity(i.val)).V)
    (algebraMap K (FiniteCompletion K lam.1)
      (KottwitzLocal.sphericalHeckeTrace πp.representation f)) a n
    (fun i => cmHarrisTowerFixedHeckeLocalTrace_eq_mul_finrank D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U ℓ lam hdiv hmodel πf hadm hirr hfix s c S₁ hiso hunr c' hsplit πp πaway e f i.val)
    (ha ℓ lam)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
