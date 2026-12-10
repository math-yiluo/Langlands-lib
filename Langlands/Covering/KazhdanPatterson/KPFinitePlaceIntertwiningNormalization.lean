import Langlands.Analysis.Meromorphic.RootHyperplanePoles
import Langlands.Covering.KazhdanPatterson.KPAdelicSphericalIntertwiningFactors
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalTwist
import Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityProof

/-! # Finite-place normalized intertwining integrals in adelic height parameters -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
set_option maxHeartbeats 900000

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open _root_.MeasureTheory NumberField IsDedekindDomain Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Global.HeckeEulerProduct
open Langlands.Global.PrimitiveAdelicHeight Langlands.KTheory
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open GlobalClassFieldTheory.Reciprocity
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Plancherel (finiteLaurentEvaluation finiteLaurentEvaluation_single)
open scoped Classical NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

private theorem exists_coordinateLaurent
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
    {B : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (P : KPPrincipalSeriesCharacter σ B ε) {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F w)
    (μ : @Measure F (borel F)) (hμ : letI : MeasurableSpace F := borel F; μ.IsAddHaarMeasure)
    (f : letI := B.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    letI := B.topology
    letI : MeasurableSpace F := borel F
    ∃ a : AddMonoidAlgebra ℂ (Fin (m + 1) → ℤ),
      ∀ z ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ w,
        let Pz := P.unramifiedTwist hϖ σ B z
        let I (X : InversionRoot w → F) := Pz.scalarValue hn
          (P.unramifiedSectionEquiv hϖ hn z f) (g⁻¹ * kpInversionLift σ hn w X * x)
        let μ₀ := Measure.pi fun _ : InversionRoot w => μ
        Integrable I μ₀ ∧ finiteLaurentEvaluation z a =
          kpIntertwiningRegularizingFactor ϖ w (kpUnramifiedRootCharacters hϖ P H c hA hσ z) *
            ∫ X, I X ∂μ₀ := by
  let : TopologicalSpace σ.Extension := B.topology
  let : MeasurableSpace F := borel F
  obtain ⟨a, ha⟩ :=
    isFiniteLaurentOn_regularizedCoordinateIntegral hϖ hn H c hA hσ μ hμ _ w rfl P g hg f x
  refine ⟨a, fun z hz => ?_⟩
  obtain ⟨T, hT⟩ := exists_hasKPIntertwiningIntegral_of_mem_chamber hϖ hn H c hA hσ P hg μ hμ hz
  have hint := (hT (P.unramifiedSectionEquiv hϖ hn z f) x).1
  rw [integrable_kpInversionMeasure_iff hg μ] at hint
  have heq := (ha z hz).symm
  dsimp only [kpCoordinateIntegral] at heq
  rw [integral_kpInversionMeasure hg μ] at heq
  exact ⟨hint, heq⟩

private def HasCoordinateIntegralContinuation
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
    {B : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ B ε)
    (w : Equiv.Perm (Fin (m + 1))) (g : σ.Extension)
    (Z : (Fin (m + 1) → ℂ) → Fin (m + 1) → ℂˣ)
    (S : Set (Fin (m + 1) → ℂ)) (R : (Fin (m + 1) → ℂ) → ℂ) : Prop :=
  letI := B.topology
  letI : MeasurableSpace F := borel F
  ∀ (μ : Measure F), μ.IsAddHaarMeasure →
    ∀ (f : (P.principalSeries hn).obj) (x : σ.Extension),
      ∃ H : (Fin (m + 1) → ℂ) → ℂ, Differentiable ℂ H ∧
        ∀ ν ∈ S,
          let Pν := P.unramifiedTwist hϖ σ B (Z ν)
          let I (X : InversionRoot w → F) := Pν.scalarValue hn
            (P.unramifiedSectionEquiv hϖ hn (Z ν) f) (g⁻¹ * kpInversionLift σ hn w X * x)
          let μ₀ := Measure.pi fun _ : InversionRoot w => μ
          Integrable I μ₀ ∧ H ν = R ν * ∫ X, I X ∂μ₀

private theorem coordinateIntegralContinuation
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
    {B : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (P : KPPrincipalSeriesCharacter σ B ε) {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F w)
    {Z : (Fin (m + 1) → ℂ) → Fin (m + 1) → ℂˣ}
    {S : Set (Fin (m + 1) → ℂ)} {R : (Fin (m + 1) → ℂ) → ℂ}
    (hZ : ∀ a : AddMonoidAlgebra ℂ (Fin (m + 1) → ℤ),
      Differentiable ℂ (fun ν => finiteLaurentEvaluation (Z ν) a))
    (hS : ∀ ν ∈ S, Z ν ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ w ∧
      kpIntertwiningRegularizingFactor ϖ w (kpUnramifiedRootCharacters hϖ P H c hA hσ (Z ν)) = R ν) :
    HasCoordinateIntegralContinuation hϖ hn P w g Z S R := by
  intro μ hμ f x
  let : TopologicalSpace σ.Extension := B.topology
  let : MeasurableSpace F := borel F
  obtain ⟨a, ha⟩ := exists_coordinateLaurent hϖ hn H c hA hσ P hg μ hμ f x
  refine ⟨fun ν => finiteLaurentEvaluation (Z ν) a, hZ a, ?_⟩
  intro ν hν Pν I μ₀
  obtain ⟨hz, hR⟩ := hS ν hν
  obtain ⟨hint, hval⟩ := ha (Z ν) hz
  exact ⟨hint, hval.trans (congrArg (fun z : ℂ => z * ∫ X, I X ∂μ₀) hR)⟩

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (v : Langlands.Global.FinitePlace K)

set_option hygiene false

local notation "r" => (m + 1)
local notation "V" => (Fin r → ℂ)
set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
set_option quotPrecheck false in
local notation "D₀" =>
  @kpNumberFieldAdelicCocycleData K _ _ n _ hζ (m + 1) c hc ρ J hJ s hs
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "eᵥ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "hnᵥ" => kpFinitePlace_natCast_ne_zero v
local notation "Hᵥ" => kpFinitePlaceHilbertPairing hζ v
local notation "hpowᵥ" => kpFinitePlace_rootsOfUnity_pow v
local notation "hdiagᵥ" => kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
local notation "hϖᵥ" => kpFiniteUniformizer_isUniformizingElement v
local notation "Mᵥ" => leviPreimage (singletons r) Cᵥ
local notation "Z" => (fun (ν : V) i => kpFiniteHeightParameter v (ν i))

variable {Bᵥ : LocalSplitData (projection Cᵥ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)} (P : KPPrincipalSeriesCharacter Cᵥ Bᵥ ε)

include hcoeff in
private theorem finitePlace_twistedCenter
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hω : P.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω)
    (ν : V) :
    (P.unramifiedTwist hϖᵥ Cᵥ Bᵥ (Z ν)).centralCharacter =
      kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v (kpEisensteinTwist D₀ c ν ω) := by
  apply MonoidHom.ext
  intro t
  let j := kpFinitePlaceAdelicCenterToPowerCenter hζ c hc ρ hcoeff hJ s hs v t
  let d := kpPowerCenterCoordinates D₀ c j
  have hd : IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D₀ j) d := by
    rw [← kpPowerCenterCoordinates_spec D₀ c j]
    refine ⟨_, 1, ⟨(mul_one _).symm, (borelDiagonal K r d).property, one_mem _⟩, fun i => ?_⟩
    simp [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, d]
  have he := kpFinitePlaceUnramifiedHeight v D₀ ν ((eᵥ).symm t.val.val)
  change borelIwasawaHeightCharacter ν (kpNumberFieldAdelicProjection D₀ j) =
    (kpUnramifiedIwasawaMultiplier hϖᵥ (Z ν) ((eᵥ).symm t.val.val).right : ℂ) at he
  rw [borelIwasawaHeightCharacter_eq_borelHeightCharacter ν hd,
    kpFinitePlaceCoverEquiv_symm_right hζ c hc ρ hJ s hs v] at he
  change borelHeightCharacter ν d = (kpUnramifiedIwasawaMultiplier hϖᵥ (Z ν)
    (projection Cᵥ t.val.val) : ℂ) at he
  have htorus := kpUnramifiedIwasawaMultiplier_diagonalUnits_mul hϖᵥ (Z ν)
    (kpTorusCoordinates Cᵥ t.val) 1
  rw [mul_one, diagonalUnits_kpTorusCoordinates Cᵥ t.val,
    kpUnramifiedIwasawaMultiplier_one, mul_one] at htorus
  have htorus' : kpUnramifiedTorusCharacter hϖᵥ Cᵥ (Z ν) t.val =
      kpUnramifiedIwasawaMultiplier hϖᵥ (Z ν) (projection Cᵥ t.val.val) := htorus.symm
  apply Units.ext
  change (P.centralCharacter t : ℂ) * (kpUnramifiedTorusCharacter hϖᵥ Cᵥ (Z ν) t.val : ℂ) =
    (kpEisensteinTwist D₀ c ν ω j : ℂ)
  rw [hω, kpEisensteinTwist_apply, htorus']
  change (ω j : ℂ) * _ = (ω j : ℂ) * borelHeightCharacter ν d
  exact congrArg ((ω j : ℂ) * ·) he.symm

include hcoeff in
private theorem finitePlace_twistedRoot
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : P.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω)
    (ν : V) {i j : Fin r} (hij : i ≠ j) {χ : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D₀ c ω i j χ) :
    kpUnramifiedRootCharacters hϖᵥ P Hᵥ c hpowᵥ hdiagᵥ (Z ν) i j =
      kpFiniteHeckeComponent v (χ * HeckeCharacter.normPower K (n * (ν i - ν j))) := by
  unfold kpUnramifiedRootCharacters
  rw [finitePlace_twistedCenter hζ c hc ρ hcoeff hJ s hs v P ω hω ν]
  refine Eq.trans ?_ (kpFinitePlaceAdelicPowerRootCharacter_twist_eq_finiteHeckeComponent
    hζ c hc ρ hJ s hs hcoeff v ω ν hij hχ)
  apply MonoidHom.ext
  intro a
  exact kpFinitePlaceAdelicCenterCharacter_rootPower hζ c hc ρ hcoeff hJ s hs v
    (kpEisensteinTwist D₀ c ν ω) i j hij a

private theorem finiteHecke_norm_twist_uniformizer_lt_one
    {χ : HeckeCharacter K} {β : ℝ}
    (hχ : ∀ x : Ideles K, ‖(χ.onIdeles x : ℂ)‖ =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β) (z : ℂ) (hz : 0 < β + z.re) :
    ‖(kpFiniteHeckeComponent v (χ * HeckeCharacter.normPower K z) (kpFiniteUniformizer v) : ℂ)‖ < 1 := by
  let ψ := χ * HeckeCharacter.normPower K z
  have hnorm (x : Ideles K) : ‖(ψ.onIdeles x : ℂ)‖ =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ (β + z.re) := by
    have hpos := IdeleAbsoluteValue.full_pos K x
    change ‖(χ.onIdeles x : ℂ) * ((HeckeCharacter.normPower K z).onIdeles x : ℂ)‖ = _
    rw [norm_mul, hχ x, HeckeCharacter.normPower_onIdeles,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_add hpos]
  change ‖(ψ.finiteComponent v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
    (kpFiniteUniformizer v)) : ℂ)‖ < 1
  rw [kpFiniteUniformizer_map, norm_finiteComponent_uniformizer_of_norm_onIdeles hnorm]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    (neg_neg_of_pos hz)

private theorem inverseTateFactor_norm_twist (χ : HeckeCharacter K) (z : ℂ) :
    kpInverseTateFactor (kpFiniteUniformizer v)
      (kpFiniteHeckeComponent v (χ * HeckeCharacter.normPower K z)) = 1 - coeff χ v z := by
  calc
    _ = (LocalFactor.PadicAbelian.lFactor (CompletionPadic.topologicalData v)
      ((χ * HeckeCharacter.normPower K z).finiteComponent v) 0)⁻¹ :=
        kpInverseTateFactor_finiteCompletion v _
    _ = (LocalFactor.PadicAbelian.lFactor (CompletionPadic.topologicalData v)
      (χ.finiteComponent v) z)⁻¹ :=
        congrArg Inv.inv (by simpa only [zero_add] using finiteTateFactor_mul_normPower χ v 0 z)
    _ = _ := by rw [lFactor_eq, inv_inv]

private theorem differentiable_finiteHeightLaurent
    (a : AddMonoidAlgebra ℂ (Fin r → ℤ)) :
    Differentiable ℂ (fun ν : V => finiteLaurentEvaluation (Z ν) a) := by
  have hZ (i : Fin r) : Differentiable ℂ (fun ν : V => ((Z ν i : ℂˣ) : ℂ)) :=
    Complex.differentiable_exp.comp ((differentiable_apply i).const_mul _)
  induction a using AddMonoidAlgebra.induction_linear with
  | zero =>
    simp only [map_zero]
    exact differentiable_const (c := (0 : ℂ))
  | add a b ha hb => simpa only [map_add] using ha.fun_add hb
  | single a b =>
    simp only [finiteLaurentEvaluation_single, Units.val_zpow_eq_zpow_val]
    have hprod : Differentiable ℂ (fun ν : V => ∏ i, ((Z ν i : ℂˣ) : ℂ) ^ a i) :=
      Langlands.Analysis.Meromorphic.differentiable_finsetProd_apply Finset.univ fun i _ =>
        (hZ i).zpow (m := a i) (Or.inl fun ν => Units.ne_zero (Z ν i))
    exact hprod.const_mul b

include hcoeff in
private theorem finitePlace_chamber_and_factors
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {l : Fin r → ℝ} (hl : IsKPEisensteinExponent D₀ c ω l)
    (hω : P.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω)
    {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j))
    (w : Equiv.Perm (Fin r)) (ν : V)
    (hν : ∀ ij ∈ permutationInversions r w, l ij.2 + (ν ij.2).re < l ij.1 + (ν ij.1).re) :
    Z ν ∈ kpUnramifiedConvergenceChamber hϖᵥ P Hᵥ c hpowᵥ hdiagᵥ w ∧
      kpIntertwiningRegularizingFactor (kpFiniteUniformizer v) w
        (kpUnramifiedRootCharacters hϖᵥ P Hᵥ c hpowᵥ hdiagᵥ (Z ν)) =
        ∏ ij ∈ permutationInversions r w, (1 - coeff (χ ij.1 ij.2) v ((n : ℂ) * (ν ij.1 - ν ij.2))) := by
  let root := kpUnramifiedRootCharacters hϖᵥ P Hᵥ c hpowᵥ hdiagᵥ (Z ν)
  let t (i j : Fin r) : ℂ := (n : ℂ) * (ν i - ν j)
  have hroot (i j : Fin r) (hij : i < j) : root i j =
      kpFiniteHeckeComponent v (χ i j * HeckeCharacter.normPower K (t i j)) :=
    finitePlace_twistedRoot hζ c hc ρ hcoeff hJ s hs v P hω ν hij.ne (hχ i j hij)
  constructor
  · intro ij hij
    have hlt := ((mem_permutationInversions_iff r w ij).mp hij).1
    have hpos : 0 < (n : ℝ) * (l ij.1 - l ij.2) + (t ij.1 ij.2).re := by
      simp only [t, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero, Complex.sub_re]
      rw [← mul_add]
      exact mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (by linarith [hν ij hij])
    change ‖(root ij.1 ij.2 (kpFiniteUniformizer v) : ℂ)‖ < 1
    rw [hroot _ _ hlt]
    exact finiteHecke_norm_twist_uniformizer_lt_one v ((hχ _ _ hlt).norm_onIdeles hl hlt.ne) _ hpos
  · unfold kpIntertwiningRegularizingFactor
    refine Finset.prod_congr rfl fun ij hij => ?_
    have hlt := ((mem_permutationInversions_iff r w ij).mp hij).1
    exact (congrArg (kpInverseTateFactor (kpFiniteUniformizer v)) (hroot _ _ hlt)).trans
      (inverseTateFactor_norm_twist v (χ ij.1 ij.2) (t ij.1 ij.2))

/-- The finite-place Weyl integral of an unramified deformation, multiplied by
its reciprocal local Hecke factors, has an entire scalar continuation. -/
def KPFinitePlaceIntertwiningNormalizationStatement : Prop :=
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin r → ℝ), IsKPEisensteinExponent D₀ c ω l →
    P.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω →
    ∀ (w : Equiv.Perm (Fin r)) (g : (Cᵥ).Extension),
      projection Cᵥ g = permutation r Fᵥ w →
    ∀ (χ : Fin r → Fin r → HeckeCharacter K),
      (∀ i j, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
    HasCoordinateIntegralContinuation hϖᵥ hnᵥ P w g Z
      {ν | ∀ ij ∈ permutationInversions r w, l ij.2 + (ν ij.2).re < l ij.1 + (ν ij.1).re}
      (fun ν => ∏ ij ∈ permutationInversions r w,
        (1 - coeff (χ ij.1 ij.2) v ((n : ℂ) * (ν ij.1 - ν ij.2))))

set_option maxHeartbeats 120000 in
theorem kpFinitePlaceIntertwiningNormalization :
    KPFinitePlaceIntertwiningNormalizationStatement hζ c hc ρ hcoeff hJ s hs v P := by
  intro ω l hl hω w g hg χ hχ
  exact coordinateIntegralContinuation hϖᵥ hnᵥ Hᵥ c hpowᵥ hdiagᵥ P hg
    (differentiable_finiteHeightLaurent v)
    (finitePlace_chamber_and_factors hζ c hc ρ hcoeff hJ s hs v P hl hω hχ w)

end Langlands.KazhdanPatterson.WeilHilbertSymbol
