import Langlands.Covering.CentralCoverIntertwiningNormalizedLevi
import Langlands.Covering.CentralCoverIntertwiningIntegralMajorant

/-! Absolute integrability against compactly supported tests of the normalized
Levi restrictions on a covering chart. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Global.EisensteinConstantTerm (conjAdelic conjAdelic_coe)
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom]
  [IsAffine V.X.left] [IsAffine M'.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
  [IsClosedImmersion (iV ≫ q).hom.hom.left] (π' : Q ⟶ M')
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact q K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (σ : rationalSubgroup F G →* E)
  {jU : parabolicUnipotentImage F p iU →* E} (jV : parabolicUnipotentImage F q iV →* E)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (hjU : IsUnipotentLift π σ _ jU) (hjV : IsUnipotentLift π σ _ jV)

local notation "H" => InfiniteAdelicGroupPoints F M'
local notation "Vₐ" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
local notation "Γ" => intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w)
local notation "ν" => intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)
local notation "wi" => σ (rationalInnerPoint F G w)
local notation "lift" => jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))

/-- The normalized source restriction in the intertwining integral, evaluated using a
continuous local lift of the target Levi. -/
def coverIntertwiningLeviIntegrand (φ : E → ℂ) (lam : ComplexCharacterParameter F P)
    (b : H → E) (e : E) (m : H) (x : LeftCosetSpace Γ) : ℂ :=
  let y := wi⁻¹ * lift (Quotient.out x) * e
  let δP := parameterPower F P (-halfModulusParameter F P) (map F M' P (c ≫ l) (ofInfinite F M' m))
  (δP * φ (wi⁻¹ * b m * wi * y)) * hK.heightPower lam (π y)

/-- Compactly supported tests on a chart of the target Levi give integrable products
with the normalized source restrictions of a covering intertwining integral. -/
def CoverIntertwiningLeviTestingStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  have := ‹IsClosedImmersion q.hom.hom.left›;
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹LocallyOfFiniteType Q.X.hom›;
  have := ‹IsAffine Q.X.left›;
  have := hK'
  have := hπ
  have := hσ
  have := hjU
  have := hjV
  IsConnectedReductive G → IsParabolicSubgroup p → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsRationalLeviSubgroup l → IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
  IsRationalLeviSubgroup l' → IsWeylConjugation p l q l' w c → l' ≫ π' = 𝟙 M' →
  ∀ (φ : E → ℂ), Continuous φ → (∀ n : parabolicUnipotentImage F p iU, ∀ e, φ (jU n * e) = φ e) →
  ∀ (lam : ComplexCharacterParameter F P) (e : E) (O : Set H), IsOpen O →
  ∀ (b : H → E), ContinuousOn b O →
    (∀ m ∈ O, π (b m) = map F Q G q (map F M' Q l' (ofInfinite F M' m))) →
    ∀ (ω : Measure H) [IsFiniteMeasureOnCompacts ω],
    ∀ (θ : H → ℂ), Continuous θ → HasCompactSupport θ → tsupport θ ⊆ O →
    ∀ (B : LeftCosetSpace Γ → ℝ) (W : E → ℝ), Integrable B ν → Continuous W →
      (∀ m ∈ O, Integrable (intertwiningIntegrand hK π σ iU (iV ≫ q) lift w φ lam (b m * e)) ν) →
      (∀ x m, m ∈ O →
        ‖intertwiningIntegrand hK π σ iU (iV ≫ q) lift w φ lam (b m * e) x‖ ≤ B x * W (b m * e)) →
      Integrable (fun z : H × LeftCosetSpace Γ =>
        coverIntertwiningLeviIntegrand iU l iV w c hK (π := π) σ jV φ lam b e z.1 z.2 *
          θ z.1) (ω.prod ν)

set_option maxHeartbeats 2600000 in
theorem coverIntertwiningLeviTesting :
    CoverIntertwiningLeviTestingStatement iU l iV l' π' w c hK hK' σ jV hπ hσ hjU hjV := by
  classical
  intro hG hp hU hl hq hV hl' hw hproj φ hφc hφU lam e O hO b hb hbp ω _ θ hθ hθc hθO B W hB hW hInt hBound
  let j := iV ≫ q
  have hClosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : IsClosed (Vₐ : Set (AdelicGroupPoints F G)) := hClosed
  let : LocallyCompactSpace Vₐ := hClosed.locallyCompactSpace
  let : PolishSpace Vₐ := hClosed.polishSpace
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
    (isDiscrete_intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w))
  let : SFinite ν := by
    unfold intertwiningMeasure AdelicSubgroupPoints.normalizedHaarMeasure
      LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    infer_instance
  let incl := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)
  have hlift : IsUnipotentLift π σ _ lift :=
    ⟨hjV.continuous.comp (continuous_subtype_val.subtype_mk _), fun x => hjV.lift (incl x),
      fun x hx => hjV.rational (incl x) hx⟩
  let mP (m : H) := map F M' P (c ≫ l) (ofInfinite F M' m)
  let mQ (m : H) := map F M' Q l' (ofInfinite F M' m)
  let δP (m : H) := parameterPower F P (-halfModulusParameter F P) (mP m)
  let a (m : H) := wi⁻¹ * b m * wi
  have ha (m : H) (hm : m ∈ O) : π (a m) = map F P G p (mP m) := by
    simp only [a, map_mul, map_inv, hσ (rationalInnerPoint F G w), hbp m hm, mP, map_comp_eq_map_map]
    exact (hw.adelic_comp_eq (ofInfinite F M' m)).symm
  have hSource (m : H) (hm : m ∈ O) (n : parabolicUnipotentImage F p iU) (y : E) :
      φ (a m * (jU n * y)) = φ (a m * y) := by
    let : IsClosedImmersion (iU ≫ p).hom.hom.left := hU.1.isClosedSubgroup.comp
      (inferInstance : IsClosedImmersion p.hom.hom.left)
    let : IsAffine U.X.left := isAffine_of_isAffineHom (iU ≫ p).hom.hom.left
    let : Smooth U.X.hom := hU.1.smooth
    let A := conjAdelic p iU hU.1.isNormal (mP m)
    have hA (n : parabolicUnipotentImage F p iU) : (A n).val = (MulAut.conj (π (a m))) n.val := by
      change (A n).val = π (a m) * n.val * (π (a m))⁻¹
      rw [conjAdelic_coe, ha m hm]
    have hconj (r : (map F U G (iU ≫ p)).toMonoidHom.range) :
        (MulAut.conj (π (a m))).toMonoidHom r.val ∈ parabolicUnipotentImage F p iU := by
      change (MulAut.conj (π (a m))) r.val ∈ parabolicUnipotentImage F p iU
      rw [← hA r]
      exact (A r).property
    have hLift := coverUnipotentConjugation F G U (iU ≫ p) hU.1.isUnipotent inferInstance
      E π hπ (parabolicUnipotentImage F p iU) jU jU hjU.lift hjU.lift (a m) hconj n
    have hMove : a m * jU n = jU (A n) * a m :=
      eq_mul_of_mul_inv_eq (hLift.trans (congrArg jU (Subtype.ext (hA n).symm)))
    rw [← mul_assoc, hMove, mul_assoc, hφU]
  let J := coverIntertwiningLeviIntegrand iU l iV w c hK (π := π) σ jV φ lam b e
  have hPc : Continuous mP := (map F M' P (c ≫ l)).continuous.comp (ofInfinite F M').continuous
  have hQc : Continuous mQ := (map F M' Q l').continuous.comp (ofInfinite F M').continuous
  have hδP : Continuous δP := (continuous_parameterPower_univ _).comp hPc
  have hJ : Continuous (fun z : O × LeftCosetSpace Γ => J z.1 z.2) := by
    apply ((show IsOpenQuotientMap (id : O → O) from IsOpenQuotientMap.id).prodMap
      (LeftCosetSpace.isOpenQuotientMap_mk Γ)).continuous_comp_iff.mp
    change Continuous (fun z : O × Vₐ => J z.1 (LeftCosetSpace.mk Γ z.2))
    let y (n : Vₐ) := wi⁻¹ * lift n * e
    have hEq : (fun z : O × Vₐ => J z.1 (LeftCosetSpace.mk Γ z.2)) =
        fun z => (δP z.1 * φ (a z.1 * y z.2)) * hK.heightPower lam (π (y z.2)) := by
      funext z
      have he := coverIntertwiningIntegrand_mk hK iU j w hπ hσ hjU hlift hU
        (φ := fun y => φ (a z.1 * y))
        (hSource z.1 z.1.property) lam e z.2
      simpa only [intertwiningIntegrand, parameterTwist, y, a, J, coverIntertwiningLeviIntegrand,
        δP, mP, mul_assoc]
        using congrArg (δP z.1 * ·) he
    rw [hEq]
    have haC : Continuous (fun m : O => a m) :=
      (continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp hb)).mul continuous_const
    have hyC : Continuous y := (continuous_const.mul hlift.continuous).mul continuous_const
    exact ((hδP.comp (continuous_subtype_val.comp continuous_fst)).mul
      (hφc.comp ((haC.comp continuous_fst).mul (hyC.comp continuous_snd)))).mul
      ((hK.continuous_heightPower lam).comp (hπ.isCoveringMap.continuous.comp (hyC.comp continuous_snd)))
  let f (z : H × LeftCosetSpace Γ) := J z.1 z.2 * θ z.1
  have hfcont : ContinuousOn f (O ×ˢ univ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have ht : Continuous (fun z : (O ×ˢ (univ : Set (LeftCosetSpace Γ))) =>
        (⟨z.val.1, z.property.1⟩, z.val.2) : _ → O × LeftCosetSpace Γ) :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact (hJ.comp ht).mul (hθ.comp (continuous_fst.comp continuous_subtype_val))
  have hfzero (m : H) (hm : m ∉ O) (x : LeftCosetSpace Γ) : f (m, x) = 0 := by
    change J m x * θ m = 0
    rw [image_eq_zero_of_notMem_tsupport (fun hz => hm (hθO hz)), mul_zero]
  have hfmeas : AEStronglyMeasurable f (ω.prod ν) := by
    have he : f = (O ×ˢ (univ : Set (LeftCosetSpace Γ))).piecewise f 0 := by
      funext ⟨m, x⟩
      by_cases hm : m ∈ O
      · have hz : (m, x) ∈ O ×ˢ (univ : Set (LeftCosetSpace Γ)) := ⟨hm, mem_univ _⟩
        simp [Set.piecewise, hz]
      · have hz : (m, x) ∉ O ×ˢ (univ : Set (LeftCosetSpace Γ)) := fun h => hm h.1
        simpa [Set.piecewise, hz] using hfzero m hm x
    have hMeas : Measurable ((O ×ˢ (univ : Set (LeftCosetSpace Γ))).piecewise f 0) :=
      hfcont.measurable_piecewise continuousOn_const (hO.measurableSet.prod MeasurableSet.univ)
    exact he ▸ hMeas.aestronglyMeasurable
  have hFormula (m : H) (hm : m ∈ O) := coverIntertwiningNormalizedLevi iU l iV l' π' w c
    hK hK' jV hπ hσ hjU hjV hG hp hU hl hq hV hl' hw hproj φ hφc hφU lam
    (ofInfinite F M' m) (b m) (hbp m hm) e
  have hjInt (m : H) (hm : m ∈ O) : Integrable (J m) ν :=
    (hFormula m hm).2.1.mp (hInt m hm)
  let weight (m : H) := ‖parameterPower F Q (-halfModulusParameter F Q) (mQ m) /
    parameterPower F P lam (mP m)‖ * ((∫ x, B x ∂ν) * W (b m * e))
  have hwC : ContinuousOn weight O := by
    refine (((continuous_parameterPower_univ _).comp hQc).continuousOn.div
      ((continuous_parameterPower_univ _).comp hPc).continuousOn (fun m _ => parameterPower_ne_zero _ _)).norm.mul ?_
    exact continuousOn_const.mul (hW.comp_continuousOn (hb.mul continuousOn_const))
  obtain ⟨C, hC⟩ := (hθc.isCompact.image_of_continuousOn (hwC.mono hθO)).bddAbove
  have hNorm (m : H) (hm : m ∈ O) : (∫ x, ‖J m x‖ ∂ν) ≤ weight m := by
    let c₀ := ‖parameterPower F Q (-halfModulusParameter F Q) (mQ m) / parameterPower F P lam (mP m)‖
    let src := intertwiningIntegrand hK π σ iU j lift w φ lam (b m * e)
    have hEq : (∫ x, ‖J m x‖ ∂ν) = c₀ * (∫ x, ‖src x‖ ∂ν) := (hFormula m hm).2.2
    have hIntg : (∫ x, ‖src x‖ ∂ν) ≤ (∫ x, B x ∂ν) * W (b m * e) := by
      rw [← integral_mul_const]
      exact integral_mono (hInt m hm).norm (hB.mul_const _) (fun x => hBound x m hm)
    exact hEq.trans_le (mul_le_mul_of_nonneg_left hIntg (norm_nonneg _))
  apply (integrable_prod_iff hfmeas).2
  refine ⟨Eventually.of_forall fun m => ?_, ?_⟩
  · by_cases hm : m ∈ O
    · exact (hjInt m hm).mul_const (θ m)
    · simp only [hfzero m hm]
      exact integrable_zero _ _ _
  · refine ((hθ.integrable_of_hasCompactSupport hθc).norm.mul_const C).mono'
      hfmeas.norm.integral_prod_right' (Eventually.of_forall fun m => ?_)
    by_cases hm : m ∈ tsupport θ
    · have hNonneg : 0 ≤ ∫ x, ‖f (m, x)‖ ∂ν := integral_nonneg (fun _ => norm_nonneg _)
      rw [Real.norm_of_nonneg hNonneg]
      change (∫ x, ‖J m x * θ m‖ ∂ν) ≤ ‖θ m‖ * C
      simp_rw [norm_mul, integral_mul_const]
      rw [mul_comm _ ‖θ m‖]
      exact mul_le_mul_of_nonneg_left ((hNorm m (hθO hm)).trans (hC ⟨m, hm, rfl⟩)) (norm_nonneg _)
    · simp only [f, image_eq_zero_of_notMem_tsupport hm, zero_mul, mul_zero, norm_zero, integral_zero, le_refl]

end Langlands.Covering.CentralCover
