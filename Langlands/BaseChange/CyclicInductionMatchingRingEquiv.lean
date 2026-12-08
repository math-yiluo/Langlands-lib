import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.CyclicInductionMatchingTransport
import Langlands.BaseChange.RegularSigmaLiftTransport
import Langlands.BaseChange.WeylHaarScaling

/-! # Transport of cyclic induction matching under changes of fields -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Langlands.JacquetLanglands

universe u v u' v'

/-- Bicontinuous field isomorphisms preserve the residue-normalized absolute value. -/
theorem residueNormalizedAbsoluteValue_ringEquiv
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F']
    (e : F ≃+* F') (he : Continuous e) (he' : Continuous e.symm) (x : F) :
    LocalField.residueNormalizedAbsoluteValue F' (e x) =
      LocalField.residueNormalizedAbsoluteValue F x := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : e x ≠ 0 := (map_ne_zero e).2 hx
  let : MeasurableSpace F := borel F
  let : MeasurableSpace F' := borel F'
  let : BorelSpace F := ⟨rfl⟩
  let : BorelSpace F' := ⟨rfl⟩
  let μ : Measure F := Measure.addHaar
  let ν : Measure F' := μ.map e
  let : μ.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar (G := F)).IsAddHaarMeasure
  let : ν.IsAddHaarMeasure := e.toAddEquiv.isAddHaarMeasure_map μ he he'
  have hmeas : Measurable (e : F → F') := he.measurable
  have hmap : ν.map (fun y => e x * y) = (μ.map (fun y => x * y)).map e := by
    change (μ.map e).map _ = _
    rw [Measure.map_map (continuous_const_mul _).measurable hmeas,
      Measure.map_map hmeas (continuous_const_mul _).measurable]
    congr 1
    funext y
    exact (e.map_mul x y).symm
  rw [map_mul_residueAbsolute F' ν (e x) hx', map_mul_residueAbsolute F μ x hx,
    Measure.map_smul _ hmeas.aemeasurable] at hmap
  obtain ⟨C, hC, hC0⟩ := exists_compact_mem_nhds (0 : F')
  have hpos : ν C ≠ 0 := (Measure.measure_pos_of_mem_nhds (μ := ν) hC0).ne'
  have hfin : ν C ≠ ⊤ := hC.measure_lt_top.ne
  have hscale := congrArg (fun m : Measure F' => m C) hmap
  simp only [Measure.smul_apply, Measure.nnreal_smul_coe_apply] at hscale
  have hAbs := inv_inj.mp (ENNReal.coe_inj.mp ((ENNReal.mul_left_inj hpos hfin).mp hscale))
  exact congrArg Subtype.val hAbs

section Fields

variable {F : Type u} {E : Type v} {F' : Type u'} {E' : Type v'}
  [Field F] [Field E] [Algebra F E] [Field F'] [Field E'] [Algebra F' E']
  {m d : ℕ}

variable (eF : F ≃+* F') (eE : E ≃+* E')
  (hAlg : ∀ a : F, eE (algebraMap F E a) = algebraMap F' E' (eF a))

/-- The basis with coordinates given by transporting the old coordinates. -/
def basisUnderRingEquiv (b : Module.Basis (Fin d) F E) : Module.Basis (Fin d) F' E' :=
  Module.Basis.ofEquivFun
    { toEquiv := (eE.symm.toEquiv.trans b.equivFun.toEquiv).trans
        (Equiv.piCongrRight fun _ : Fin d => eF.toEquiv)
      map_add' := by
        intro x y
        funext i
        simp [Module.Basis.equivFun_apply]
      map_smul' := by
        intro a x
        have hInv : eE.symm (algebraMap F' E' a) = algebraMap F E (eF.symm a) := by
          apply eE.injective
          rw [eE.apply_symm_apply, hAlg, eF.apply_symm_apply]
        funext i
        change eF (b.repr (eE.symm (a • x)) i) = a * eF (b.repr (eE.symm x) i)
        rw [Algebra.smul_def a, map_mul, hInv, ← Algebra.smul_def, map_smul]
        simp [eF.apply_symm_apply] }

theorem basisUnderRingEquiv_repr_apply (b : Module.Basis (Fin d) F E) (x : E) (i : Fin d) :
    (basisUnderRingEquiv eF eE hAlg b).repr (eE x) i = eF (b.repr x i) := by
  rw [basisUnderRingEquiv, Module.Basis.ofEquivFun_repr_apply]
  change eF (b.repr (eE.symm (eE x)) i) = _
  rw [eE.symm_apply_apply]

variable [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace F'] [TopologicalSpace E']
  (heF : Continuous eF) (heF' : Continuous eF.symm)
  (heE : Continuous eE) (heE' : Continuous eE.symm)

local notation "gEquiv" => generalLinearRingEquiv (n := m * d) eF heF heF'
local notation "hEquiv" => generalLinearRingEquiv (n := m) eE heE heE'

private theorem restrictionEmbedding_ringEquiv (b : Module.Basis (Fin d) F E)
    (γ : GeneralLinear m E) :
    gEquiv (restrictionEmbedding b m γ) =
      restrictionEmbedding (basisUnderRingEquiv eF eE hAlg b) m (hEquiv γ) := by
  let b' := basisUnderRingEquiv eF eE hAlg b
  have hBasis (l : Fin d) : eE (b l) = b' l := by
    apply b'.repr.injective
    ext k
    rw [basisUnderRingEquiv_repr_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    by_cases h : l = k <;> simp [h, eq_comm]
  ext i j
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [generalLinearRingEquiv_apply_apply, restrictionEmbedding_finProd,
    restrictionEmbedding_finProd, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, generalLinearRingEquiv_apply_apply, ← hBasis, ← map_mul,
    basisUnderRingEquiv_repr_apply]

private theorem charpolyResultant_ringEquiv (γ δ : GeneralLinear m E) :
    charpolyResultant (hEquiv γ) (hEquiv δ) = eE (charpolyResultant γ δ) := by
  change Polynomial.resultant (γ.val.map eE.toRingHom).charpoly (δ.val.map eE.toRingHom).charpoly = _
  rw [Matrix.charpoly_map, Matrix.charpoly_map,
    Polynomial.natDegree_map_eq_of_injective eE.injective,
    Polynomial.natDegree_map_eq_of_injective eE.injective, Polynomial.resultant_map_map]
  rfl

variable (σ : E ≃ₐ[F] E) (σ' : E' ≃ₐ[F'] E')
  (hσ : ∀ x : E, eE (σ x) = σ' (eE x))

include hσ in
omit [TopologicalSpace F] [TopologicalSpace F'] in
private theorem cyclicResultantProduct_ringEquiv (γ : GeneralLinear m E) :
    cyclicResultantProduct σ' d (hEquiv γ) = eE (cyclicResultantProduct σ d γ) := by
  have hPow (k : ℕ) (x : E) : eE ((σ ^ k) x) = (σ' ^ k) (eE x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσ, ih]
  have hAct (k : ℕ) :
      entrywiseAut (σ' ^ k) m (hEquiv γ) = hEquiv (entrywiseAut (σ ^ k) m γ) :=
    (generalLinearRingEquiv_entrywiseAut eE heE heE' (hPow k) γ).symm
  simp only [cyclicResultantProduct, hAct, charpolyResultant_ringEquiv, map_prod]

include hAlg hσ in
omit [TopologicalSpace F] [TopologicalSpace F'] in
private theorem inductionTransferFactorTwo_ringEquiv
    (κ' : F'ˣ →* Circle) (e₀ : E) (γ : GeneralLinear m E) :
    inductionTransferFactorTwo κ' σ' d (eE e₀) (hEquiv γ) =
      inductionTransferFactorTwo (κ'.comp (Units.map eF.toMonoidHom)) σ d e₀ γ := by
  have hUnit (a : Fˣ) :
      algebraMap F' E' (Units.map eF.toMonoidHom a : F'ˣ).val =
          eE e₀ * cyclicResultantProduct σ' d (hEquiv γ) ↔
        algebraMap F E a.val = e₀ * cyclicResultantProduct σ d γ := by
    rw [cyclicResultantProduct_ringEquiv eE heE heE' σ σ' hσ, ← map_mul]
    change algebraMap F' E' (eF a.val) = _ ↔ _
    rw [← hAlg, eE.injective.eq_iff]
  by_cases h : ∃ a : Fˣ, algebraMap F E a.val = e₀ * cyclicResultantProduct σ d γ
  · obtain ⟨a, ha⟩ := h
    rw [AuxiliaryTransfer.inductionTransferFactorTwo_eq_of_algebraMap κ' (eE e₀) ((hUnit a).2 ha),
      AuxiliaryTransfer.inductionTransferFactorTwo_eq_of_algebraMap _ e₀ ha]
    rfl
  · have h' : ¬ ∃ a : F'ˣ,
        algebraMap F' E' a.val = eE e₀ * cyclicResultantProduct σ' d (hEquiv γ) := by
      rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := (Units.mapEquiv eF.toMulEquiv).surjective a
      exact h ⟨x, (hUnit x).1 ha⟩
    rw [AuxiliaryTransfer.inductionTransferFactorTwo_eq_zero κ' (eE e₀) h',
      AuxiliaryTransfer.inductionTransferFactorTwo_eq_zero _ e₀ h]

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [ValuativeRel F'] [IsNonarchimedeanLocalField F']

include hAlg hσ heF heF' in
private theorem inductionTransferFactor_ringEquiv (b : Module.Basis (Fin d) F E)
    (κ' : F'ˣ →* Circle) (e₀ : E) (γ : GeneralLinear m E) :
    inductionTransferFactor (basisUnderRingEquiv eF eE hAlg b) κ' σ' (eE e₀) (hEquiv γ) =
      inductionTransferFactor b (κ'.comp (Units.map eF.toMonoidHom)) σ e₀ γ := by
  have hAlgHom : (algebraMap F' E').comp eF.toRingHom = eE.toRingHom.comp (algebraMap F E) :=
    RingHom.ext fun x => (hAlg x).symm
  have hNorm (x : E) : Algebra.norm F' (eE x) = eF (Algebra.norm F x) := by
    rw [Algebra.norm_eq_of_equiv_equiv eF eE hAlgHom x, eF.apply_symm_apply]
  have hDisc (γ : GeneralLinear m E) :
      weylDiscriminant (hEquiv γ) = eE (weylDiscriminant γ) :=
    (map_weylDiscriminant eE.toRingHom γ).symm
  have hDisc' (g : GeneralLinear (m * d) F) :
      weylDiscriminant (gEquiv g) = eF (weylDiscriminant g) :=
    (map_weylDiscriminant eF.toRingHom g).symm
  simp only [inductionTransferFactor, inductionTransferFactorOne,
    ← restrictionEmbedding_ringEquiv eF eE hAlg heF heF' heE heE',
    hDisc, hDisc', hNorm, residueNormalizedAbsoluteValue_ringEquiv eF heF heF',
    inductionTransferFactorTwo_ringEquiv eF eE hAlg heE heE' σ σ' hσ]

end Fields

/-- Cyclic induction matching pulls back through compatible bicontinuous field isomorphisms,
using the transported basis, automorphism, and scalar in the transfer factor. -/
def CyclicInductionMatchingRingEquivStatement : Prop :=
  ∀ (F : Type u) (E : Type v) (F' : Type u') (E' : Type v')
    [Field F] [Field E] [Field F'] [Field E'] [Algebra F E] [Algebra F' E']
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace F'] [ValuativeRel F'] [IsNonarchimedeanLocalField F']
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [IsModuleTopology F E]
    [TopologicalSpace E'] [IsTopologicalRing E'] [T2Space E'] [IsModuleTopology F' E']
    (m d : ℕ)
    [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace (GeneralLinear (m * d) F')] [BorelSpace (GeneralLinear (m * d) F')]
    [MeasurableSpace (GeneralLinear m E')] [BorelSpace (GeneralLinear m E')]
    (eF : F ≃+* F') (eE : E ≃+* E')
    (heF : Continuous eF) (heF' : Continuous eF.symm)
    (heE : Continuous eE) (heE' : Continuous eE.symm)
    (hAlg : ∀ a : F, eE (algebraMap F E a) = algebraMap F' E' (eF a))
    (b : Module.Basis (Fin d) F E) (σ : E ≃ₐ[F] E) (σ' : E' ≃ₐ[F'] E'),
    (∀ x : E, eE (σ x) = σ' (eE x)) →
    ∀ (κ' : F'ˣ →* Circle) (e₀ : E)
      (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
      (φ' : GeneralLinear (m * d) F' → ℂ) (f' : GeneralLinear m E' → ℂ),
    let eG := generalLinearRingEquiv (n := m * d) eF heF heF'
    let eH := generalLinearRingEquiv (n := m) eE heE heE'
    AreKappaMatching (basisUnderRingEquiv eF eE hAlg b) κ' σ' (eE e₀)
        (μG.map eG) (μH.map eH) φ' f' →
      AreKappaMatching b (κ'.comp (Units.map eF.toMonoidHom)) σ e₀ μG μH (φ' ∘ eG) (f' ∘ eH)

set_option maxHeartbeats 1500000 in
theorem cyclicInductionMatchingRingEquiv : CyclicInductionMatchingRingEquivStatement.{u, v, u', v'} := by
  intro F E F' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m d _ _ _ _ _ _ _ _
    eF eE heF heF' heE heE' hAlg b σ σ' hσ κ' e₀ μG μH φ' f' eG eH hMatch
  let b' := basisUnderRingEquiv eF eE hAlg b
  rw [← areWeightedTransferMatching_iff_areKappaMatching] at hMatch ⊢
  have hPull := cyclicInductionMatchingTransport F E F' E' m d eG eH
    (restrictionEmbedding b m) (restrictionEmbedding b' m)
    (isClosedEmbedding_restrictionEmbedding b).continuous.measurable
    (isClosedEmbedding_restrictionEmbedding b').continuous.measurable
    (restrictionEmbedding_ringEquiv eF eE hAlg heF heF' heE heE' b)
    (fun g hg => (generalLinearRingEquiv_isRegularSemisimple_iff eF heF heF' _).2 hg)
    (κ'.comp GeneralLinear.determinant) (inductionTransferFactor b' κ' σ' (eE e₀))
    μG μH φ' f' hMatch
  have hChar : (κ'.comp GeneralLinear.determinant).comp eG.toMonoidHom =
      (κ'.comp (Units.map eF.toMonoidHom)).comp GeneralLinear.determinant := by
    apply MonoidHom.ext
    intro g
    change κ' (GeneralLinear.determinant (eG g)) =
      κ' (Units.map eF.toMonoidHom (GeneralLinear.determinant g))
    rw [show GeneralLinear.determinant (eG g) = _ from determinant_generalLinearRingEquiv eF heF heF' g]
  have hFactor : inductionTransferFactor b' κ' σ' (eE e₀) ∘ eH =
      inductionTransferFactor b (κ'.comp (Units.map eF.toMonoidHom)) σ e₀ := by
    funext γ
    exact inductionTransferFactor_ringEquiv eF eE hAlg heF heF' heE heE' σ σ' hσ b κ' e₀ γ
  rw [hChar, hFactor] at hPull
  exact hPull

end Langlands.BaseChange
