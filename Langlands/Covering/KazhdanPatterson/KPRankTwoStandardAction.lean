import Langlands.Covering.KazhdanPatterson.KPRankTwoCartanAction
import Langlands.Covering.KazhdanPatterson.KPRankTwoTraceBound
import Langlands.Covering.KazhdanPatterson.KPCoverStandardTest
import Langlands.Covering.KazhdanPatterson.KPTameSphericalCharacter
import Langlands.Automorphic.ConstantSpectralPresentation

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa CoverSphericalModel Multiplicative ValuativeRel
open NormalizedTwoCocycle.Extension (projection sectionMap)
open _root_.MeasureTheory Hecke RankTwoMoments
open Hecke.HeckeAlgebra.Corner (doubleCoset)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private theorem tame_degree_nonzero {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    (h : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1) : (n : 𝓀[F]) ≠ 0 := by
  let a := Units.mk0 (n : F) hn
  have ha : Langlands.Plancherel.fieldNormUnits F a = 1 := by
    apply Units.ext
    apply NNReal.eq
    exact (Langlands.Plancherel.fieldNormUnits_val F a).trans h
  have hU : a ∈ FML.unitGroup F := by
    rw [← Langlands.Plancherel.fieldNormUnits_ker F, MonoidHom.mem_ker]
    exact ha
  have hv : valuation F ((n : 𝒪[F]) : F) = 1 :=
    (Valuation.mem_unitGroup_iff F (valuation F) a).mp hU
  have hu : IsUnit (n : 𝒪[F]) := (Valuation.integer.integers (valuation F)).isUnit_of_one' hv
  have hr := hu.map (IsLocalRing.residue 𝒪[F])
  rw [map_natCast] at hr
  exact hr.ne_zero

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem first_tuple (π : Fˣ) : kpStandardTuple 1 π 1 = uniformizerDiagonal π rankTwoFirst.val := by
  funext i
  fin_cases i <;> simp [kpStandardTuple, uniformizerDiagonal, rankTwoFirst]

private theorem first_half (π : Fˣ) (ho : FML.ord F (π : F) = 1) :
    kpDiagonalHalfModulus F (uniformizerDiagonal π rankTwoFirst.val) =
      (Real.sqrt (LocalField.residueCardinality F : ℝ))⁻¹ := by
  have h := kpDiagonalHalfModulus_sq_pow ho rankTwoFirst 1
  rw [pow_one, rankTwoFirst_degree, Int.toNat_one, one_mul, pow_one] at h
  have hn : 0 ≤ kpDiagonalHalfModulus F (uniformizerDiagonal π rankTwoFirst.val) :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split <;> positivity
  exact (Real.sqrt_sq hn).symm.trans ((congrArg Real.sqrt h).trans (Real.sqrt_inv _))

section Transfer
variable {E C V W : Type} [Group E] [Group C] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [MeasurableSpace E] [BorelSpace E] (M : CoverSphericalModel (ValuativeRel.valuation F) 1 E C)
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ E V} {τ : Representation ℂ E W}

private theorem transfer_action (hr : M.HasSphericalRecursion) (ho : FML.ord F (M.ϖ : F) = 1)
    (I : OpenSubgroup E) (hj : M.κ.range = I.toSubgroup) (hc : IsCompact (I : Set E))
    (μ : Measure E) [μ.IsHaarMeasure] (hρ : IsSmooth ρ)
    (z : Multiplicative (Fin 2 → ℤ) →* ℂˣ) (hz : z (ofAdd 1) = M.χ M.tC)
    (x : fixedVectors ρ I.toSubgroup) (hx : x.val ≠ 0)
    (f : V →ₗ[ℂ] W) (hf : Function.Injective f) (hi : ∀ g y, f (ρ g y) = τ g (f y))
    (hl : ∀ w y : fixedVectors τ I.toSubgroup, w ≠ 0 → ∃ a : ℂ, y = a • w)
    (p : W →ₗ[ℂ] ℂ) (hp : p (f x) ≠ 0)
    (hs : M.IsSemiSpherical (fun g => p (τ g (f x))))
    (ht : ∀ a g, p (τ (M.t a * g) (f x)) = ((z * M.latticeModulus) a : ℂ) * p (τ g (f x))) :
    M.cartanFactor rankTwoFirst •
      cornerAction μ ρ hρ I hc (doubleCoset I hc μ (M.t (ofAdd rankTwoFirst.val))) x =
      ((z (ofAdd (Pi.single 0 1)) : ℂ) + z (ofAdd (Pi.single 1 1))) • x := by
  have hfixed (y : fixedVectors ρ I.toSubgroup) : f y ∈ fixedVectors τ I.toSubgroup :=
    fun g => (hi g.val y).symm.trans (congrArg f (y.property g))
  have he : (fun g => (p.comp f) (ρ g x)) = fun g => p (τ g (f x)) := funext fun g => congrArg p (hi g x)
  refine M.rankTwo_cornerAction I hj μ hc ρ hρ hr ho z hz x ?_ (p.comp f) hp (he.symm ▸ hs) ?_
  · intro y
    obtain ⟨a, ha⟩ := hl ⟨_, hfixed x⟩ ⟨_, hfixed y⟩ (fun h =>
      hx (hf ((congrArg Subtype.val h).trans (map_zero f).symm)))
    exact ⟨a, Subtype.ext (hf ((congrArg Subtype.val ha).trans (map_smul f a x.val).symm))⟩
  · intro a g
    simp only [LinearMap.comp_apply, hi]
    exact ht a g
end Transfer
namespace KPPrincipalSeriesCharacter

variable {n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

local notation "ϖ" => (LocalFieldData.ofInstances F).uniformizerUnit
local notation "A" => (P.principalSeries hn).obj
local notation "z" => P.rankTwoSphericalPair H hσ hA

set_option maxHeartbeats 1500000 in
/-- The eigenvalue identities for the two standard power double cosets on any
smooth spherical subrepresentation, with Hermitian symmetry under unitarizability. -/
def HasRankTwoStandardAction (L : KPGenuineSmoothRep.{0,0} σ D.topology ε)
    (hD : IsKPNormalizedIntegralSplitData σ D hn) : Prop :=
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    let U := kpLiftOpenSubgroup σ D
    let hU := isCompact_kpLiftOpenSubgroup hD
    (IsUnitarizable L.obj.representation → Hermitian (z)) ∧
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure],
      let f := kpCoverStandardTest σ μ U hU ϖ
      ∀ x : fixedVectors L.obj.representation U.toSubgroup,
        cornerAction μ L.obj.representation L.obj.isSmooth U hU (f 1) x =
          ((Real.sqrt (LocalFieldData.ofInstances F).residueCardinality : ℂ) * RankTwoMoments.trace (z)) • x ∧
        cornerAction μ L.obj.representation L.obj.isSmooth U hU (f 2) x = det (z) • x

include hζ hn1 hH in
set_option maxHeartbeats 2600000 in
theorem hasRankTwoStandardAction (L : KPGenuineSmoothRep.{0,0} σ D.topology ε)
    (hk : letI := D.topology; fixedVectors L.obj.representation D.lift.range ≠ ⊥)
    (he : letI := D.topology; SmoothRep.IsSubrepresentation L.obj (A)) :
    P.HasRankTwoStandardAction H hσ hA L hD := by
  let := D.topology
  let := D.isTopologicalGroup
  let := D.t2Space
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let U := kpLiftOpenSubgroup σ D
  have hU := isCompact_kpLiftOpenSubgroup hD
  have htame := tame_degree_nonzero hn hn1
  constructor
  · intro hb
    obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    exact (P.rankTwoSphericalPair_bounds H hσ hA hD hζ hn1 hH htame L he hb x hne hx).1
  intro μ hμ f x
  constructor
  · by_cases hx : x.val = 0
    · rw [show x = 0 from Subtype.ext hx, map_zero, smul_zero]
    have hkx := x.property
    obtain ⟨i, hf⟩ := he
    let y := SmoothRep.hom i x.val
    have hy : y ≠ 0 := fun h => hx (hf (h.trans (map_zero (SmoothRep.hom i)).symm))
    have hky : y ∈ fixedVectors (A).representation D.lift.range := fun g =>
      ((SmoothRep.hom i).isIntertwining _ _ g.val x.val).symm.trans (congrArg (SmoothRep.hom i) (hkx g))
    have hunr (a : Subgroup.center σ.Extension) (ha : a.val ∈ D.lift.range) :
        P.rankTwoAmbientCharacter a = 1 := by
      apply Units.ext
      apply smul_left_injective ℂ hy
      exact ((P.rankTwoAmbientCharacter_action hn a y).symm.trans (hky ⟨_, ha⟩)).trans (one_smul ℂ y).symm
    have ho : FML.ord F (ϖ : F) = 1 := by
      rw [FML.ord_of_ne_zero F (Units.ne_zero _)]
      change ((LocalFieldData.ofInstances F).ord _ : WithTop ℤ) = 1
      rw [LocalFieldData.uniformizerUnit_val, LocalFieldData.ord_uniformizer]; rfl
    have hϖ := PositiveSpherical.isUniformizingElement_of_ord_eq_one ho
    let M := kpCoverSphericalModel hD hζ hn1 hA H 0 hH hσ hϖ ε P.rankTwoAmbientCharacter P.coefficient hunr
    have hr := kpCover_recursion hD hζ hn1 hA H 0 hH hσ hϖ ε P.rankTwoAmbientCharacter P.coefficient hunr
    have hmax := isMaximalCommutative_kpTameInducingSubgroup σ H 0 hσ hζ hH htame
    have hl := eq_smul_of_fixed_normalizedIntegral σ D hn H 0 hA hσ
      (hilbertNormResiduePairing_skew hζ hH) (hilbertNormResiduePairing_radical hζ hH)
      hmax (by decide) hD ε P
    obtain ⟨p, hp, hs, ht⟩ := P.exists_rankTwoPrincipalFunctional H hσ hA hD hζ hn1 hH hϖ hunr y hy hky
    have hv := transfer_action M hr ho U (range_kpSphericalIntegralLift hD) hU μ L.obj.isSmooth
      (P.rankTwoPowerLattice H hσ hA) (P.rankTwoPowerLattice_scalar H hσ hA) x hx
      (SmoothRep.hom i).toLinearMap hf ((SmoothRep.hom i).isIntertwining _ _) hl p hp hs ht
    rw [P.rankTwoPowerLattice_axis, P.rankTwoPowerLattice_axis] at hv
    dsimp only [f, kpCoverStandardTest]
    rw [first_tuple, first_half _ ho, Complex.ofReal_inv, div_inv_eq_mul, mul_comm, mul_smul,
      map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, mul_smul]
    exact congrArg (fun y => (Real.sqrt (LocalField.residueCardinality F : ℝ) : ℂ) • y) hv
  · change cornerAction μ L.obj.representation L.obj.isSmooth U hU (f (Fin.last 2)) x = _
    dsimp only [f]
    rw [kpCoverStandardTest_last]
    apply Subtype.ext
    exact (Hecke.doubleCosetOperator_coe_of_mem_normalizer U hU μ L.obj.representation L.obj.isSmooth
      (Subgroup.center_le_normalizer _ (scalarPowerLift_mem_center σ n hA ϖ)) x).trans
        (P.rankTwoSphericalPair_scalar H hσ hA L he x)

end KPPrincipalSeriesCharacter
end Langlands.KazhdanPatterson
