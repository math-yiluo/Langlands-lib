import Langlands.BaseChange.CompactJacquetAmbientWeylHaar
import Langlands.BaseChange.CompactJacquetSlopeWeylIntegral
import Langlands.BaseChange.KappaJacquetChamberWeyl

/-! # Equality of the Weyl integrands for compact Jacquet restriction -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory QuotientIntegration
  TraceFormula TwistedVanDijk _root_.Topology
open scoped NNReal ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

universe u uV

open Classical in
set_option maxHeartbeats 600000 in
private theorem integral_mul_character_on_orbit
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {hρ : IsAdmissible ρ} {A : Module.End ℂ V}
    (ω : G →* Circle) (hω : ∀ x, ρ x ∘ₗ A = (ω x : ℂ) • (A ∘ₗ ρ x))
    (g : G) (Θ f : G → ℂ)
    (hΘ : ∀ x, HasTwistedCharacterValue ρ hρ A (x⁻¹ * g * x) (Θ (x⁻¹ * g * x)))
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) g)))
    (p : LeftQuotient (twistedCentralizer (MonoidHom.id G) g) → G)
    (hp : ∀ x, p (leftQuotientMap _ x) = x⁻¹ * g * x) :
    (∫ q, f (p q) * Θ (p q) ∂ν) =
      Θ g * (if h : ∀ x ∈ twistedCentralizer (MonoidHom.id G) g, ω x = 1 then
        weightedOrbitalIntegral ω g h ν f else 0) := by
  classical
  let χ := Circle.toUnits.comp ω
  have hg : HasTwistedCharacterValue ρ hρ A g (Θ g) := by simpa using hΘ 1
  have hcov (x : G) : Θ (x⁻¹ * g * x) = (ω x : ℂ) * Θ g := by
    have h := hg.kappaConj (χ := χ) (hω x⁻¹)
    simp only [map_inv, inv_inv] at h
    exact (hΘ x).unique h
  by_cases h : ∀ x ∈ twistedCentralizer (MonoidHom.id G) g, ω x = 1
  · rw [dite_eq_left h, weightedOrbitalIntegral, ← integral_const_mul]
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [show p (Quotient.mk _ x) = x⁻¹ * g * x from hp x,
        hcov, weightedOrbitFunction_mk]
      ac_rfl
  · rw [dite_eq_right h, mul_zero]
    push Not at h
    obtain ⟨x, hx, hxω⟩ := h
    have hfix : x⁻¹ * g * x = g := hx
    have he := hcov x
    rw [hfix] at he
    have hne : (ω x : ℂ) - 1 ≠ 0 := by
      intro hz
      exact hxω (Subtype.ext (sub_eq_zero.mp hz))
    have hzero : Θ g = 0 := (mul_eq_zero.mp (show ((ω x : ℂ) - 1) * Θ g = 0 by
      rw [sub_mul, one_mul, ← he, sub_self])).resolve_left hne
    have hf : (fun q => f (p q) * Θ (p q)) = fun _ => 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h y =>
        rw [show p (Quotient.mk _ y) = y⁻¹ * g * y from hp y,
          hcov, hzero, mul_zero, mul_zero]
    rw [hf, integral_zero]

section Chamber

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape (n + 1))
  [MeasurableSpace (GeneralLinear (n + 1) F)] [BorelSpace (GeneralLinear (n + 1) F)]
  [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
  [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F) V)
  (κ : Fˣ →* Circle) (hκ : Continuous κ) (hρ : IsAdmissible ρ)
  (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ ρ A)

local notation "δ" => LocalFieldData.leviModulus (LocalFieldData.ofInstances F) B
local notation "ρJ" => B.normalizedJacquetOf δ ρ
local notation "AJ" => kappaNormalizedJacquetEnd B hA

set_option maxHeartbeats 1500000 in
private theorem compare_integrands_at_fixed_centralizers
    (hJ : IsAdmissible ρJ) (m : B.Levi F) (hm : m ∈ compactJacquetSlopeChamber B)
    (hreg : IsRegularSemisimple (B.leviEmbedding F m))
    {H : Subgroup (GeneralLinear (n + 1) F)} {C : Subgroup (B.Levi F)}
    (hH : H = glCentralizer (B.leviEmbedding F m))
    (hC : C = twistedCentralizer (MonoidHom.id (B.Levi F)) m)
    (e : C ≃ₜ* H) (he : ∀ x, (e x).val = B.leviEmbedding F x.val)
    (μG : Measure (GeneralLinear (n + 1) F)) [μG.IsHaarMeasure]
    (μC : Measure C) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    [(μC.map e).IsMulRightInvariant]
    (νG : Measure (LeftQuotient H)) (νM : Measure (LeftQuotient C))
    (hνG : IsCompatible H μG (μC.map e) νG)
    (hνM : IsCompatible C (orbitalDescentLeviHaar F B) μC νM)
    (pG : LeftQuotient H → GeneralLinear (n + 1) F) (pM : LeftQuotient C → B.Levi F)
    (hpG : ∀ x, pG (leftQuotientMap H x) = x⁻¹ * B.leviEmbedding F m * x)
    (hpM : ∀ x, pM (leftQuotientMap C x) = x⁻¹ * m * x)
    (ΘG : GeneralLinear (n + 1) F → ℂ) (ΘM : B.Levi F → ℂ)
    (hΘG : ∀ g, IsRegularSemisimple g → HasTwistedCharacterValue ρ hρ A g (ΘG g))
    (hΘM : ∀ l, (∀ i, IsRegularSemisimple (l i)) → HasTwistedCharacterValue ρJ hJ AJ l (ΘM l))
    (f : SchwartzBruhat (GeneralLinear (n + 1) F)) :
    (residueAbsoluteNNReal F (weylDiscriminant (B.leviEmbedding F m)) : ℂ) *
        (∫ q, f (pG q) * ΘG (pG q) ∂νG) =
      (μG.real (integralGL F (n + 1)) : ℂ) *
        ((∏ i, residueAbsoluteNNReal F (weylDiscriminant (m i)) : ℝ≥0) : ℂ) *
          (∫ q, kappaParabolicConstantTerm F B κ hκ f (pM q) * ΘM (pM q) ∂νM) := by
  classical
  subst H C
  let g := B.leviEmbedding F m
  let ee := leviCentralizerEquiv B m (glCentralizer_le_leviSubgroup_of_isRegularSemisimple B m hreg)
  have hee : e = ee := by
    apply ContinuousMulEquiv.ext
    intro x
    exact Subtype.ext (he x)
  subst e
  let μT := μC.map ee
  have _ : BorelSpace (B.Levi F) := inferInstance
  let _ : μT.IsHaarMeasure := ee.isHaarMeasure_map μC
  let _ : μT.IsMulRightInvariant := inferInstanceAs (μC.map ee).IsMulRightInvariant
  have hvalueG (x : GeneralLinear (n + 1) F) :=
    hΘG (x⁻¹ * g * x) (isRegularSemisimple_conj hreg x)
  have hvalueM (x : B.Levi F) := hΘM (x⁻¹ * m * x) (fun i =>
    isRegularSemisimple_conj (isRegularSemisimple_block B hreg i) (x i))
  have hG := integral_mul_character_on_orbit (κ.comp determinant) hA.2
    g ΘG f hvalueG νG pG hpG
  have hM := integral_mul_character_on_orbit (leviKappaCharacter κ B)
    (kappaNormalizedJacquetEnd_covariance B hA δ) m ΘM (kappaParabolicConstantTerm F B κ hκ f)
    hvalueM νM pM hpM
  change (∫ q, f (pG q) * ΘG (pG q) ∂νG) = ΘG g * kappaOrbitalIntegral κ g νG f at hG
  change (∫ q, kappaParabolicConstantTerm F B κ hκ f (pM q) * ΘM (pM q) ∂νM) =
    ΘM m * leviKappaOrbitalIntegral κ B m νM (kappaParabolicConstantTerm F B κ hκ f) at hM
  let χ := g.val.charpoly
  let E := Polynomial.SplittingField χ
  let _ : NontriviallyNormedField F := LocalGalois.localNormedField F
  let _ : CompleteSpace F := LocalGalois.localNormedField_complete F
  let _ : NontriviallyNormedField E := LocalField.FiniteExtension.normedField F E
  let _ : NormedAlgebra F E := LocalField.FiniteExtension.normedAlgebra F E
  let _ : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
  let _ : IsNonarchimedeanLocalField E := LocalField.FiniteExtension.isLocalField F E
  let φ := algebraMap F E
  have hφ : IsClosedEmbedding φ := (algebraMap_isometry (𝕜 := F) (𝕜' := E)).isClosedEmbedding
  have hφv := LocalField.FiniteExtension.algebraMap_vle_iff F E
  obtain ⟨s, d, hd⟩ := exists_blockDiagonalization_of_splits B φ m hreg
    (Polynomial.SplittingField.splits χ)
  obtain ⟨heq, hlt⟩ := (mem_compactJacquetSlopeChamber_iff_diagonal B φ hφv m s d hd).mp hm
  have hpoint := kappaJacquetChamberWeyl B (ρ := ρ) (κ := κ) (φ := φ) hφ hφv hκ hρ A hA hJ
    m hreg s d hd heq hlt μG μT νG hνG μC rfl νM hνM f (hΘG g hreg)
    (hΘM m (isRegularSemisimple_block B hreg))
  rw [hG, hM]
  simpa only [mul_assoc] using hpoint

/-- In the regular block coordinates of a fixed slope torus, the ambient Weyl integrand
is the Levi Weyl integrand of the weighted constant term, scaled by the ambient compact volume. -/
def CompactJacquetWeylIntegrandsStatement : Prop :=
  ∀ (hJ : IsAdmissible ρJ) (T : CompactJacquetSlopeTorus F B) (a : B.Levi F)
    (ha : IsRegularSemisimple (B.leviEmbedding F a))
    (hT : glCentralizer (B.leviEmbedding F a) = T.val.val),
    let Ts := blockCentralizerTorus B a ha
    let C := twistedCentralizer (MonoidHom.id (B.Levi F)) a
    ∀ (μG : Measure (GeneralLinear (n + 1) F)) [μG.IsHaarMeasure]
      (μC : Measure C) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
      [(μC.map (T.leviCentralizerToTorus a ha hT)).IsMulRightInvariant]
      (νG : Measure (LeftQuotient T.val.val)) (νM : Measure (LeftQuotient C))
      (ν : ∀ i, Measure (LeftQuotient (Ts i).val)),
      IsCompatible T.val.val μG (μC.map (T.leviCentralizerToTorus a ha hT)) νG →
      IsCompatible C (orbitalDescentLeviHaar F B) μC νM →
      MeasurePreserving (blockWeylLeviQuotientEquiv B a ha) νM (Measure.pi ν) →
      ∀ (ΘG : GeneralLinear (n + 1) F → ℂ) (ΘM : B.Levi F → ℂ),
        (∀ g, IsRegularSemisimple g → HasTwistedCharacterValue ρ hρ A g (ΘG g)) →
        (∀ l, (∀ i, IsRegularSemisimple (l i)) → HasTwistedCharacterValue ρJ hJ AJ l (ΘM l)) →
        ∀ (f : SchwartzBruhat (GeneralLinear (n + 1) F)) (t : T.val.regularPoints),
          t ∈ T.val.compactJacquetSlopePoints B T.le_levi →
          T.val.compactJacquetSlopeOrbitIntegrand B νG T.val.discriminantWeight
              (fun g => f g * ΘG g) t =
            (μG.real (integralGL F (n + 1)) : ℂ) *
              blockWeylLeviOrbitIntegrand Ts T ν
                (fun l => kappaParabolicConstantTerm F B κ hκ f l * ΘM l)
                (T.blockRegularTorusPoint a ha hT t)

set_option maxHeartbeats 1700000 in
theorem compactJacquetWeylIntegrands : CompactJacquetWeylIntegrandsStatement B ρ κ hκ hρ A hA := by
  intro hJ T a ha hT Ts C μG _ μC _ _ _ νG νM ν hνG hνM hpres ΘG ΘM hΘG hΘM f t ht
  let r := T.blockRegularTorusPoint a ha hT t
  let m : B.Levi F := fun i => (r i).val.val
  have hem : B.leviEmbedding F m = t.val.val := leviEmbedding_leviTorusProductEquiv T a ha hT t.val
  have hm : m ∈ compactJacquetSlopeChamber B :=
    ((T.mem_chamber_blockRegularTorusPoint_iff a ha hT t).mpr ht).1
  have hreg : IsRegularSemisimple (B.leviEmbedding F m) := hem.symm ▸ t.property
  have htr : glCentralizer (B.leviEmbedding F m) = T.val.val := by
    rw [hem, T.val.glCentralizer_eq_of_regularPoint]
  have hC : C = twistedCentralizer (MonoidHom.id (B.Levi F)) m := by
    ext x
    change (x⁻¹ * a * x = a) ↔ (x⁻¹ * m * x = m)
    have hemb (l : B.Levi F) :
        (x⁻¹ * l * x = l) ↔ B.leviEmbedding F x ∈ glCentralizer (B.leviEmbedding F l) := by
      change (x⁻¹ * l * x = l) ↔
        ((B.leviEmbedding F x)⁻¹ * B.leviEmbedding F l * B.leviEmbedding F x =
          B.leviEmbedding F l)
      simp only [← map_inv, ← map_mul, (B.leviEmbedding_injective F).eq_iff]
    rw [hemb, hemb, hT, htr]
  let e := blockWeylLeviQuotientEquiv B a ha
  let pG := fun q => T.val.ordinaryOrbitMap (q, t)
  let pM := fun q => blockWeylOrbit Ts (e q) r
  have hpG (x) : pG (leftQuotientMap T.val.val x) = x⁻¹ * B.leviEmbedding F m * x := by
    dsimp only [pG]
    rw [hem, T.val.ordinaryOrbitMap_mk]
  have hpM (x) : pM (leftQuotientMap C x) = x⁻¹ * m * x := by
    change blockWeylOrbit Ts (blockWeylLeviQuotientEquiv B a ha (Quotient.mk _ x)) r = _
    rw [blockWeylLeviQuotientEquiv_mk]
    rfl
  have hpoint := compare_integrands_at_fixed_centralizers B ρ κ hκ hρ A hA hJ m hm hreg
    htr.symm hC (T.leviCentralizerToTorus a ha hT) (T.leviCentralizerToTorus_apply_val a ha hT)
    μG μC νG νM hνG hνM pG pM hpG hpM ΘG ΘM hΘG hΘM f
  let _ (i : Fin B.length) : SecondCountableTopology (Ts i).val :=
    IsInducing.subtypeVal.secondCountableTopology
  let _ (i : Fin B.length) : SecondCountableTopology (LeftQuotient (Ts i).val) :=
    (leftQuotient_isOpenQuotientMap (Ts i).val).secondCountableTopology
  have hme : MeasurableEmbedding e := e.measurableEmbedding
  have hM : (∫ q, kappaParabolicConstantTerm F B κ hκ f (pM q) * ΘM (pM q) ∂νM) =
      ∫ q, kappaParabolicConstantTerm F B κ hκ f (blockWeylOrbit Ts q r) *
        ΘM (blockWeylOrbit Ts q r) ∂Measure.pi ν :=
    hpres.integral_comp hme (fun q =>
      kappaParabolicConstantTerm F B κ hκ f (blockWeylOrbit Ts q r) * ΘM (blockWeylOrbit Ts q r))
  rw [hM] at hpoint
  have hweights : T.val.discriminantWeight t =
      residueAbsoluteNNReal F (weylDiscriminant (B.leviEmbedding F m)) := by
    rw [hem]
    rfl
  have hweightsM : blockWeylDiscriminantWeight Ts r =
      ∏ i, residueAbsoluteNNReal F (weylDiscriminant (m i)) := rfl
  simp only [WeylTorus.compactJacquetSlopeOrbitIntegrand, blockWeylLeviOrbitIntegrand,
    ← hweightsM, ← hweights, Complex.real_smul, ← mul_assoc] at hpoint ⊢
  calc
    _ = ((Nat.card (T.val.LeviRationalWeylGroup B) : ℝ≥0∞)⁻¹).toReal •
        ((T.val.discriminantWeight t : ℂ) * ∫ q, f (pG q) * ΘG (pG q) ∂νG) := by
          rw [Complex.real_smul]
          ring
    _ = _ := by
      rw [hpoint, Complex.real_smul]
      ring

end Chamber

end Langlands.BaseChange
