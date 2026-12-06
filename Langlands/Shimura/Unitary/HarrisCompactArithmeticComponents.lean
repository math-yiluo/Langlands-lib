import Langlands.Shimura.Unitary.HarrisNormalizedAdelicQuotient
import Langlands.Shimura.Unitary.HarrisArithmeticSubgroup
import Langlands.Shimura.Unitary.HarrisLevelFreeSmall
import Langlands.Shimura.Unitary.HarrisSimilitudeAdelicComparison
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact
import Langlands.Shimura.Unitary.UnitaryLocalPoints
import Langlands.TraceFormula.CompactOpenOrbitalIntegral
import Langlands.Representation.Induction.FiniteProductTensorBijectiveProof

/-! # Compact arithmetic components for the Harris division groups -/

noncomputable section

open NumberField _root_.Algebra Set Topology
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Shimura

open Global QuotientIntegration

section OpenDoubleCoset

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ : Subgroup G) (K : OpenSubgroup G)

private abbrev rightChartSubgroup (t : G) : Subgroup K :=
  (Γ.comap (MulAut.conj t).toMonoidHom).subgroupOf K.toSubgroup

private theorem compactSpace_rightChart [CompactSpace (LeftCosetSpace Γ)] (t : G) :
    CompactSpace (LeftCosetSpace (rightChartSubgroup Γ K t)) := by
  let Δ := rightChartSubgroup Γ K t
  let f (z : K) := LeftCosetSpace.mk Γ (t * z.val)
  have he (x y : K) : f x = f y ↔
      LeftCosetSpace.mk Δ x = LeftCosetSpace.mk Δ y := by
    rw [LeftCosetSpace.mk_eq_mk_iff Δ]
    change LeftCosetSpace.mk Γ (t * x.val) = LeftCosetSpace.mk Γ (t * y.val) ↔
      t * (y.val * x.val⁻¹) * t⁻¹ ∈ Γ
    rw [LeftCosetSpace.mk_eq_mk_iff, mul_inv_rev]
    simp only [mul_assoc]
  let a : LeftCosetSpace Δ → LeftCosetSpace Γ :=
    Quotient.lift f fun x y h => (he x y).mpr (Quotient.sound h)
  have hac : Continuous a :=
    Continuous.quotient_lift ((LeftCosetSpace.continuous_mk Γ).comp
      (continuous_subtype_val.const_mul t)) _
  have hai : Function.Injective a := by
    intro x y h
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Δ x
    obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective Δ y
    exact (he x y).mp h
  have hao : IsOpenMap a := by
    intro s hs
    have hpre : IsOpen ((LeftCosetSpace.mk Δ) ⁻¹' s) :=
      hs.preimage (LeftCosetSpace.continuous_mk Δ)
    rw [← image_preimage_eq s (LeftCosetSpace.mk_surjective Δ), image_image]
    change IsOpen (f '' ((LeftCosetSpace.mk Δ) ⁻¹' s))
    have hval : IsOpenMap (Subtype.val : K → G) :=
      K.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
    exact ((LeftCosetSpace.isOpenQuotientMap_mk Γ).isOpenMap.comp
      ((Homeomorph.mulLeft t).isOpenMap.comp hval)) _ hpre
  let d := DoubleCoset.mk Γ K.toSubgroup t
  have hr : range a = compactOpenDoubleCoset Γ K d := by
    rw [compactOpenDoubleCoset_mk]
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨k, rfl⟩ := LeftCosetSpace.mk_surjective Δ q
      exact ⟨k.val, k.property, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨LeftCosetSpace.mk Δ ⟨k, hk⟩, rfl⟩
  have hc : IsClosed (range a) := by
    rw [hr, ← isOpen_compl_iff]
    have hc' : (compactOpenDoubleCoset Γ K d)ᶜ =
        ⋃ b : {b : DoubleCoset.Quotient (Γ : Set G) (K : Set G) // b ≠ d},
          compactOpenDoubleCoset Γ K b.val := by
      ext p
      obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ p
      change leftQuotientMap Γ x ∈ _ ↔ leftQuotientMap Γ x ∈ _
      simp only [mem_compl_iff, leftQuotientMap_mem_compactOpenDoubleCoset, mem_iUnion]
      exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.property⟩
    rw [hc']
    exact isOpen_iUnion fun b => isOpen_compactOpenDoubleCoset Γ K b.val
  let ha := IsOpenEmbedding.of_continuous_injective_isOpenMap hac hai hao
  exact (show IsClosedEmbedding a from ⟨ha.isEmbedding, hc⟩).compactSpace

end OpenDoubleCoset

namespace CentralSimpleUnitaryData

open KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "σℝ" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "G₁" => normOne σ
local notation "Gᵘ" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished
local notation "ν₁" => ((AlgebraInvolution.Points.multiplier σ ℝ).comp (G₁).subtype)

/-- In the absolute-multiplier-one slice, the unitary subgroup is open. -/
def normalizedUnitaryOpen : OpenSubgroup G₁ where
  toSubgroup := (ν₁).ker
  isOpen' := by
    have he : ((ν₁).ker : Set G₁) =
        (fun x : G₁ => (ν₁ x : ℝ)) ⁻¹' Ioi 0 := by
      ext x
      change (ν₁ x = 1) ↔ 0 < (ν₁ x : ℝ)
      have h := congrArg (fun u : ℝˣ => (u : ℝ)) x.property
      change ((ν₁ x : ℝˣ) ^ 2 : ℝˣ).val = (1 : ℝ) at h
      rw [Units.val_pow_eq_pow_val, sq_eq_one_iff] at h
      rcases h with hp | hn
      · exact iff_of_true (Units.ext hp) (hp ▸ zero_lt_one)
      · exact iff_of_false (fun h => by rw [h, Units.val_one] at hn; norm_num at hn)
          (by linarith)
    change IsOpen ((ν₁).ker : Set G₁)
    rw [he]
    exact isOpen_Ioi.preimage (Units.continuous_val.comp
      ((AlgebraInvolution.Points.continuous_multiplier σ ℝ).comp continuous_subtype_val))

/-- The open right subgroup that gives the arithmetic charts at level `U`. -/
def normalizedLevelOpen (U : CompactOpenLevel Gf) : OpenSubgroup (G₁ × Gf) where
  toSubgroup := D.normalizedUnitaryOpen.toSubgroup.prod U.subgroup
  isOpen' := D.normalizedUnitaryOpen.isOpen.prod U.openSubgroup.isOpen

/-- The chart index keeps the real multiplier sign and the finite level in one double quotient. -/
abbrev NormalizedChartIndex (U : CompactOpenLevel Gf) :=
  DoubleCoset.Quotient (D.normalizedRationalDiagonal.range : Set (G₁ × Gf))
    (D.normalizedLevelOpen U : Set (G₁ × Gf))

include C in
/-- The compact normalized adelic quotient has finitely many arithmetic charts. -/
theorem finite_normalizedChartIndex (hD : D.IsDivision) (U : CompactOpenLevel Gf) :
    Finite (D.NormalizedChartIndex U) := by
  let : Module.Finite ℚ A := D.finite_rat
  let := D.compactSpace_harrisNormalizedAdelicQuotient C hD
  exact Langlands.Induction.FiniteProductTensorBijective.finite_doubleCosetQuotient
    D.normalizedRationalDiagonal.range (D.normalizedLevelOpen U)

/-- The rational stabilizer of the finite class `g U` with multiplier one. -/
def rationalChartSubgroup (U : CompactOpenLevel Gf) (g : Gf) : Subgroup (σ).similitudes :=
  (σ).arithmeticSubgroup U.subgroup g ⊓ (σ).multiplier.ker

private def chartKernelMap (U : CompactOpenLevel Gf) (t : Gℝ) (g : Gf) :
    D.rationalChartSubgroup U g →* (σℝ).multiplier.ker := by
  let f : D.rationalChartSubgroup U g →* Gℝ :=
    ((MulAut.conj t⁻¹).toMonoidHom.comp C.rationalMap).comp
      (D.rationalChartSubgroup U g).subtype
  refine f.codRestrict _ ?_
  intro γ
  have hγ : (σ).multiplier γ.val = 1 := γ.property.2
  change (σℝ).multiplier (t⁻¹ * C.rationalMap γ.val * (t⁻¹)⁻¹) = 1
  rw [inv_inv, map_mul, map_mul, C.rationalMap_multiplier, hγ, map_one, mul_one, map_inv,
    inv_mul_cancel]

/-- The actual real unitary embedding of the rational chart stabilizer. -/
def chartUnitaryMap (U : CompactOpenLevel Gf) (t : Gℝ) (g : Gf) :
    D.rationalChartSubgroup U g →* Gᵘ :=
  (σℝ).unitaryEquivKernel.symm.toMonoidHom.comp (D.chartKernelMap C U t g)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
theorem chartUnitaryMap_inclusion (U : CompactOpenLevel Gf) (t : Gℝ) (g : Gf)
    (γ : D.rationalChartSubgroup U g) :
    (σℝ).unitaryInclusion (D.chartUnitaryMap C U t g γ) = t⁻¹ * C.rationalMap γ.val * t := by
  have h := congrArg Subtype.val
    ((σℝ).unitaryEquivKernel.apply_symm_apply (D.chartKernelMap C U t g γ))
  change (σℝ).unitaryInclusion (D.chartUnitaryMap C U t g γ) =
    t⁻¹ * C.rationalMap γ.val * (t⁻¹)⁻¹ at h
  simpa only [inv_inv] using h

/-- The stabilizer lattice for the component represented by `(t,g)`. -/
def chartUnitaryLattice (U : CompactOpenLevel Gf) (t : Gℝ) (g : Gf) : Subgroup Gᵘ :=
  (D.chartUnitaryMap C U t g).range

omit [IsScalarTower ℚ F A] in
/-- The chart subgroup is embedded faithfully in the real unitary group. -/
theorem chartUnitaryMap_injective (U : CompactOpenLevel Gf) (t : Gℝ) (g : Gf) :
    Function.Injective (D.chartUnitaryMap C U t g) := by
  let : Module.Finite ℚ A := D.finite_rat
  have hC : Function.Injective C.rationalMap := by
    rw [← C.realSimilitudesEquiv_diagonal D.totallyRealBasis]
    exact (C.realSimilitudesEquiv D.totallyRealBasis).injective.comp
      ((σ).diagonalPoints_injective ℝ)
  intro a b hab
  have h := congrArg (σℝ).unitaryInclusion hab
  simp only [chartUnitaryMap_inclusion, mul_right_cancel_iff, mul_left_cancel_iff] at h
  exact Subtype.ext (hC h)

omit [IsScalarTower ℚ F A] in
/-- Every real chart lattice is discrete in the actual unitary topology. -/
theorem discreteTopology_chartUnitaryLattice (U : CompactOpenLevel Gf) (t : Gℝ) (g : Gf) :
    DiscreteTopology (D.chartUnitaryLattice C U t g) := by
  let : Module.Finite ℚ A := D.finite_rat
  let Δ := D.chartUnitaryLattice C U t g
  let Λ := C.realArithmeticSubgroup D U g
  let : DiscreteTopology Λ := (C.realArithmeticSubgroup_closed_discrete D U g).2
  let j : Gᵘ → Gℝ := (σℝ).unitaryInclusion
  have hj : IsEmbedding j := by
    refine ⟨IsInducing.of_comp continuous_unitaryInclusion
      (continuous_fst.comp continuous_subtype_val) IsInducing.subtypeVal, ?_⟩
    exact (σℝ).unitaryInclusion_injective
  let c := (Homeomorph.mulLeft t).trans (Homeomorph.mulRight t⁻¹)
  let a (z : Δ) : Λ := ⟨c (j z.val), by
    obtain ⟨γ, hγ⟩ := z.property
    change t * (σℝ).unitaryInclusion z.val * t⁻¹ ∈ Λ
    rw [← hγ, D.chartUnitaryMap_inclusion]
    have he : t * (t⁻¹ * C.rationalMap γ.val * t) * t⁻¹ = C.rationalMap γ.val := by group
    rw [he]
    exact ⟨γ.val, γ.property.1, rfl⟩⟩
  have ha : IsEmbedding (Subtype.val ∘ a) :=
    c.isEmbedding.comp (hj.comp IsEmbedding.subtypeVal)
  exact (IsEmbedding.subtypeVal.of_comp_iff.mp ha).discreteTopology

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
include C in
/-- At a compact finite level, normalization fixes the real components of its rational
stabilizers. -/
theorem normalizedRationalDiagonal_real_of_mem (U : CompactOpenLevel Gf)
    (g : Gf) (γ : (σ).similitudes)
    (hγ : γ ∈ (σ).arithmeticSubgroup U.subgroup g) :
    (D.normalizedRationalDiagonal γ).1.val = (σ).diagonalPoints ℝ γ := by
  have habs : |(KottwitzReal.multiplier σ ((σ).diagonalPoints ℝ γ) : ℝ)| = 1 :=
    C.abs_multiplier_of_mem_realArithmeticSubgroup D U g
      (δ := C.rationalMap γ) ⟨γ, hγ, rfl⟩
  have hscale : scale σ ((σ).diagonalPoints ℝ γ) = 1 := by
    apply Units.ext
    change Real.sqrt |(KottwitzReal.multiplier σ ((σ).diagonalPoints ℝ γ) : ℝ)| = 1
    rw [habs, Real.sqrt_one]
  change (scalarPoint σ (scale σ ((σ).diagonalPoints ℝ γ)))⁻¹ * (σ).diagonalPoints ℝ γ = _
  rw [hscale, map_one, inv_one, one_mul]

variable [Module.Finite ℚ A]

private def levelUnitaryProjection (U : CompactOpenLevel Gf) : D.normalizedLevelOpen U →* Gᵘ :=
  let f : D.normalizedLevelOpen U →* Gℝ :=
    C.realSimilitudesHomeomorph.toMonoidHom.comp
      ((G₁).subtype.comp ((MonoidHom.fst G₁ Gf).comp (D.normalizedLevelOpen U).toSubgroup.subtype))
  (σℝ).unitaryEquivKernel.symm.toMonoidHom.comp
    (f.codRestrict (σℝ).multiplier.ker fun (x : D.normalizedLevelOpen U) => x.property.1)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
private theorem levelUnitaryProjection_inclusion (U : CompactOpenLevel Gf)
    (x : D.normalizedLevelOpen U) :
    (σℝ).unitaryInclusion (D.levelUnitaryProjection C U x) =
      C.realSimilitudesHomeomorph x.val.1.val :=
  congrArg Subtype.val ((σℝ).unitaryEquivKernel.apply_symm_apply _)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
private theorem continuous_levelUnitaryProjection (U : CompactOpenLevel Gf) :
    Continuous (D.levelUnitaryProjection C U) := by
  apply Continuous.subtype_mk
  exact (continuous_fst.comp continuous_subtype_val).comp
    (C.realSimilitudesHomeomorph.continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
private theorem surjective_levelUnitaryProjection (U : CompactOpenLevel Gf) :
    Function.Surjective (D.levelUnitaryProjection C U) := by
  intro y
  let a := C.realSimilitudesHomeomorph.symm ((σℝ).unitaryInclusion y)
  have ha : AlgebraInvolution.Points.multiplier σ ℝ a = 1 := by
    change (σℝ).multiplier (C.realSimilitudesHomeomorph a) = 1
    rw [ContinuousMulEquiv.apply_symm_apply]
    rfl
  let v : G₁ := ⟨a, by change (AlgebraInvolution.Points.multiplier σ ℝ a) ^ 2 = 1
                       rw [ha, one_pow]⟩
  refine ⟨⟨(v, 1), ⟨ha, U.subgroup.one_mem⟩⟩, (σℝ).unitaryInclusion_injective ?_⟩
  rw [D.levelUnitaryProjection_inclusion, ContinuousMulEquiv.apply_symm_apply]

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
private theorem levelUnitaryProjection_mem_chartUnitaryLattice (U : CompactOpenLevel Gf)
    (s : G₁) (g : Gf) (x : D.normalizedLevelOpen U)
    (hx : x ∈ rightChartSubgroup D.normalizedRationalDiagonal.range
      (D.normalizedLevelOpen U) (s, g)) :
    D.levelUnitaryProjection C U x ∈ D.chartUnitaryLattice C U
      (C.realSimilitudesHomeomorph s.val) g := by
  change (s, g) * x.val * ((s, g) : G₁ × Gf)⁻¹ ∈ D.normalizedRationalDiagonal.range at hx
  obtain ⟨γ, hγ⟩ := hx
  have hf : (σ).finiteAdelicDiagonal γ = g * x.val.2 * g⁻¹ := congrArg Prod.snd hγ
  have hfin : γ ∈ (σ).arithmeticSubgroup U.subgroup g := by
    apply AlgebraInvolution.mem_arithmeticSubgroup_iff.mpr
    rw [hf, show g⁻¹ * (g * x.val.2 * g⁻¹) * g = x.val.2 by group]
    exact x.property.2
  have hr : (σ).diagonalPoints ℝ γ = s.val * x.val.1.val * s.val⁻¹ := by
    rw [← D.normalizedRationalDiagonal_real_of_mem C U g γ hfin]
    exact congrArg (fun z : G₁ × Gf => z.1.val) hγ
  have hν : (σ).multiplier γ = 1 := by
    have hu : AlgebraInvolution.Points.multiplier σ ℝ x.val.1.val = 1 := x.property.1
    have h := congrArg (AlgebraInvolution.Points.multiplier σ ℝ) hr
    rw [map_mul, map_mul, map_inv, hu, mul_one, mul_inv_cancel] at h
    apply Units.ext
    change ((σ).multiplier γ : ℚ) = 1
    have e : (((σ).multiplier γ : ℚˣ) : ℝ) = 1 :=
      congrArg (fun u : ℝˣ => (u : ℝ)) h
    exact_mod_cast e
  refine ⟨⟨γ, hfin, hν⟩, (σℝ).unitaryInclusion_injective ?_⟩
  rw [D.chartUnitaryMap_inclusion, D.levelUnitaryProjection_inclusion,
    ← C.realSimilitudesHomeomorph_diagonal, hr, map_mul, map_mul, map_inv]
  group

/-- The unitary lattice quotient at every normalized adelic chart is compact. -/
theorem compactSpace_chartUnitaryLattice (hD : D.IsDivision) (U : CompactOpenLevel Gf)
    (s : G₁) (g : Gf) :
    CompactSpace (LeftCosetSpace (D.chartUnitaryLattice C U
      (C.realSimilitudesHomeomorph s.val) g)) := by
  let Δ := rightChartSubgroup D.normalizedRationalDiagonal.range (D.normalizedLevelOpen U) (s, g)
  let Λ := D.chartUnitaryLattice C U (C.realSimilitudesHomeomorph s.val) g
  let p := D.levelUnitaryProjection C U
  let : CompactSpace (LeftCosetSpace D.normalizedRationalDiagonal.range) :=
    D.compactSpace_harrisNormalizedAdelicQuotient C hD
  let : CompactSpace (LeftCosetSpace Δ) :=
    compactSpace_rightChart D.normalizedRationalDiagonal.range (D.normalizedLevelOpen U) (s, g)
  let f (z : D.normalizedLevelOpen U) := LeftCosetSpace.mk Λ (p z)
  have hf (δ : Δ) (z : D.normalizedLevelOpen U) : f (δ.val * z) = f z := by
    have h := D.levelUnitaryProjection_mem_chartUnitaryLattice C U s g δ.val δ.property
    change LeftCosetSpace.mk Λ (p (δ.val * z)) = _
    rw [map_mul]
    exact LeftCosetSpace.mk_subgroup_mul Λ ⟨p δ.val, h⟩ (p z)
  let a := LeftCosetSpace.lift Δ f hf
  have ha : Continuous a :=
    LeftCosetSpace.continuous_lift _ _ _ ((LeftCosetSpace.continuous_mk Λ).comp
      (D.continuous_levelUnitaryProjection C U))
  have hsurj : Function.Surjective a := by
    intro q
    obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective Λ q
    obtain ⟨x, rfl⟩ := D.surjective_levelUnitaryProjection C U y
    exact ⟨LeftCosetSpace.mk Δ x, rfl⟩
  exact hsurj.compactSpace ha

/-- A division datum has finitely many normalized adelic charts at each compact open
level, with discrete and cocompact unitary stabilizers. -/
def HarrisCompactArithmeticComponentsStatement : Prop :=
  D.IsDivision → ∀ U : CompactOpenLevel Gf,
    Finite (D.NormalizedChartIndex U) ∧ ∀ (s : G₁) (g : Gf),
      DiscreteTopology (D.chartUnitaryLattice C U (C.realSimilitudesHomeomorph s.val) g) ∧
      CompactSpace
        (LeftCosetSpace (D.chartUnitaryLattice C U (C.realSimilitudesHomeomorph s.val) g))

theorem harrisCompactArithmeticComponents :
    D.HarrisCompactArithmeticComponentsStatement C := by
  intro hD U
  exact ⟨D.finite_normalizedChartIndex C hD U, fun s g =>
    ⟨D.discreteTopology_chartUnitaryLattice C U (C.realSimilitudesHomeomorph s.val) g,
      D.compactSpace_chartUnitaryLattice C hD U s g⟩⟩

end CentralSimpleUnitaryData

end Langlands.Shimura
