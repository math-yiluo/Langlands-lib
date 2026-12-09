import Langlands.Shimura.Unitary.KottwitzSplitChartFactorSingularStatement
import Langlands.Shimura.Unitary.KottwitzSplitCentralizerFactors
import Langlands.Shimura.Unitary.KottwitzSplitSelfDualConjugation

/-! # Self-dual centralizer measures of a split chart in factor coordinates

The self-dual centralizer measures on the centralizer of `x ∈ G(ℚ_p)` and on the twisted
centralizer of `δ ∈ G(L)` at a split chart, written as transported products of measures on the
centralizers of the coordinates. Also the factor normalization `FactorSelfDualMeasures`, the
multiplier measures under scalar extension, and the lengths of the centralizer algebras. -/

noncomputable section

open NumberField IsDedekindDomain Topology MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula Langlands.Unramified Langlands.Correspondence
open Langlands.QuotientIntegration Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation

section Abstract

variable {C U H₂ V₂ : Type*} [MeasurableSpace C] [MeasurableSpace U] [MeasurableSpace H₂]
  [MeasurableSpace V₂] {ι : Type*} [Fintype ι] {H V : ι → Type*} [∀ i, MeasurableSpace (H i)]
  [∀ i, MeasurableSpace (V i)]

/-- **Measures through compatible product decompositions.** Let `Ξ : C ≃ (Π_i H_i) × H₂` and
`P : U ≃ (Π_i V_i) × V₂` be measurable equivalences and `Q : C → U` a map with `P ∘ Q` acting on
the coordinates of `Ξ` by measurable equivalences `φ_i : H_i ≃ V_i` and `φ₂ : H₂ ≃ V₂`. If `m`
is carried by `Q` to `l • μU` and `μU` by `P` to a product measure `(Π_i μ_i) × μ₂`, then `m` is
`l` times the transport by `Ξ⁻¹` of the product of the pullbacks of the `μ_i` and of `μ₂`. -/
theorem eq_smul_map_prod_of_map_eq (Ξ : C ≃ᵐ (∀ i, H i) × H₂) (Q : C → U)
    (P : U ≃ᵐ (∀ i, V i) × V₂) (φ : ∀ i, H i ≃ᵐ V i) (φ₂ : H₂ ≃ᵐ V₂)
    (hcomm : ∀ c, P (Q c) = ((fun i => φ i ((Ξ c).1 i)), φ₂ (Ξ c).2))
    (m : Measure C) (l : ENNReal) (μU : Measure U) (μ : ∀ i, Measure (V i))
    [∀ i, SigmaFinite (μ i)] (μ₂ : Measure V₂) [SigmaFinite μ₂]
    (hm : m.map Q = l • μU) (hU : μU.map P = (Measure.pi μ).prod μ₂) :
    m = l • ((Measure.pi fun i => (μ i).map (φ i).symm).prod (μ₂.map φ₂.symm)).map Ξ.symm := by
  have hs : ∀ i, SigmaFinite ((μ i).map (φ i).symm) := fun i =>
    (φ i).symm.sigmaFinite_map (μ := μ i)
  have : SigmaFinite (μ₂.map φ₂.symm) := φ₂.symm.sigmaFinite_map (μ := μ₂)
  let Ψ : ((∀ i, H i) × H₂) ≃ᵐ ((∀ i, V i) × V₂) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.piCongrRight φ) φ₂
  let e : C ≃ᵐ U := Ξ.trans (Ψ.trans P.symm)
  have he : (e : C → U) = Q := by
    funext c
    apply P.injective
    change P (P.symm (Ψ (Ξ c))) = _
    rw [MeasurableEquiv.apply_symm_apply, hcomm]
    rfl
  have hU' : μU = ((Measure.pi μ).prod μ₂).map P.symm := by
    rw [← hU, MeasurableEquiv.map_symm_map]
  have h1 : m = l • μU.map e.symm := by
    rw [← Measure.map_smul, ← hm, ← he, MeasurableEquiv.map_symm_map]
    exact e.symm.measurable.aemeasurable
  have hf : Measurable fun (x : ∀ i, V i) i => (φ i).symm (x i) :=
    measurable_pi_iff.2 fun i => (φ i).symm.measurable.comp (measurable_pi_apply i)
  rw [h1, hU', ← Measure.pi_map_pi (fun i => (φ i).symm.measurable.aemeasurable),
    Measure.map_prod_map _ _ hf φ₂.symm.measurable,
    Measure.map_map e.symm.measurable P.symm.measurable,
    Measure.map_map Ξ.symm.measurable (hf.prodMap φ₂.symm.measurable)]
  congr 2
  funext v
  change Ξ.symm (Ψ.symm (P (P.symm v))) = _
  rw [MeasurableEquiv.apply_symm_apply]
  rfl

section Transport

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {C C' : Type*} [Ring C] [Ring C'] [Algebra F C] [Algebra F C'] [FiniteDimensional F C]
  [FiniteDimensional F C'] [TopologicalSpace C] [TopologicalSpace C'] [IsModuleTopology F C]
  [IsModuleTopology F C'] [IsTopologicalRing C] [IsTopologicalRing C'] [LocallyCompactSpace C]
  [LocallyCompactSpace C'] [MeasurableSpace C] [BorelSpace C] [MeasurableSpace C']
  [BorelSpace C'] [MeasurableSpace Cˣ] [BorelSpace Cˣ] [MeasurableSpace C'ˣ] [BorelSpace C'ˣ]

/-- **Self-dual unit measures along isometric algebra isomorphisms.** An algebra isomorphism
carrying a symmetric nondegenerate form `B` to `B'` carries the unit Haar measure of the
self-dual measure of `B` to that of `B'`. -/
theorem map_unitHaarOfAdditive_selfDual_of_algEquiv (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F C) (B' : LinearMap.BilinForm F C') (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (e : C ≃ₐ[F] C') (he : ∀ a b, B' (e a) (e b) = B a b) :
    (unitHaarOfAdditive C (pairingSelfDualMeasure ψ B)).map
        (Units.map e.toRingEquiv.toMonoidHom) =
      unitHaarOfAdditive C' (pairingSelfDualMeasure ψ B') := by
  have := LocalFieldTopology.t2Space F
  have : T2Space C := t2Space_of_finiteDimensional F C
  have : T2Space C' := t2Space_of_finiteDimensional F C'
  have hc : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hc' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hval := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := C)
  have hval' := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := C')
  have h1 := map_unitHaarOfAdditive_ringEquiv e.toRingEquiv hc hc' hval hval'
    (pairingSelfDualMeasure ψ B)
  have h2 := map_pairingSelfDualMeasure_of_isometry ψ B B' hB hnd e.toLinearEquiv he
  rw [h1]
  congr 1

end Transport

section Length

/-- Restriction of scalars along a surjective ring homomorphism preserves lengths. -/
theorem length_compHom_eq {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) :
    @Module.length R S _ _ (Module.compHom S f) = Module.length S S := by
  let : Module R S := Module.compHom S f
  have : RingHomSurjective f := ⟨hf⟩
  let g : S →ₛₗ[f] S :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective g Function.bijective_id)]

/-- The length of a product ring `(Π_i A_i) × B` over itself is the sum of the lengths of the
factors over themselves. -/
theorem length_self_pi_prod {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, Ring (A i)]
    (B : Type*) [Ring B] :
    Module.length ((∀ i, A i) × B) ((∀ i, A i) × B) =
      (∑ i, Module.length (A i) (A i)) + Module.length B B := by
  classical
  let : ∀ i, Module ((∀ i, A i) × B) (A i) := fun i =>
    Module.compHom (A i) ((Pi.evalRingHom A i).comp (RingHom.fst (∀ i, A i) B))
  let : Module ((∀ i, A i) × B) B := Module.compHom B (RingHom.snd (∀ i, A i) B)
  have h := Module.length_prod ((∀ i, A i) × B) (∀ i, A i) B
  rw [Module.length_pi_of_fintype] at h
  have h1 : ∀ i, Module.length ((∀ i, A i) × B) (A i) = Module.length (A i) (A i) := fun i =>
    length_compHom_eq _ fun a => ⟨(Pi.single i a, 0), by simp⟩
  have h2 : Module.length ((∀ i, A i) × B) B = Module.length B B :=
    length_compHom_eq _ fun b => ⟨(0, b), rfl⟩
  simp only [h1, h2] at h
  exact h

/-- A finite-dimensional algebra over a field has finite length over itself. -/
theorem length_self_ne_top (k A : Type*) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] : Module.length A A ≠ ⊤ := by
  have h := Submodule.length_le_length_restrictScalars k (⊤ : Submodule A A)
  rw [Module.length_top] at h
  refine ne_top_of_le_ne_top ?_ h
  rw [Module.length_eq_finrank]
  exact ENat.natCast_ne_top _

/-- A field has length one over itself. -/
theorem length_self_field (k : Type*) [Field k] : Module.length k k = 1 := by
  rw [Module.length_eq_finrank, Module.finrank_self]
  rfl

end Length

end Abstract

section Multiplier

variable {p : ℕ} [Fact p.Prime]

/-- The canonical topology of `GL_1(ℚ_p)`. -/
local instance rationalGeneralLinearOneTopology :
    TopologicalSpace (GeneralLinear 1 (PadicField.rational p).Carrier) :=
  (PadicField.rational p).canonicalGeneralLinearTopology 1

/-- The inverse of `baseMatrixOneEquiv` reads off the entry of a `1 × 1` matrix. -/
theorem baseMatrixOneEquiv_symm_apply' (M : Matrix (Fin 1) (Fin 1) ℚ_[p]) :
    (baseMatrixOneEquiv (p := p)).symm M = (baseFieldEquiv p).symm (M 0 0) := by
  apply (baseMatrixOneEquiv (p := p)).injective
  rw [RingEquiv.apply_symm_apply, baseMatrixOneEquiv_apply, AlgEquiv.apply_symm_apply]
  ext i j
  fin_cases i
  fin_cases j
  rfl

/-- `baseMatrixOneEquiv` is continuous. -/
theorem continuous_baseMatrixOneEquiv :
    Continuous (baseMatrixOneEquiv (p := p) : BaseField p → Matrix (Fin 1) (Fin 1) ℚ_[p]) := by
  have : (baseMatrixOneEquiv (p := p) : BaseField p → Matrix (Fin 1) (Fin 1) ℚ_[p]) =
      fun s => matrixOneRingEquiv ℚ_[p] (baseFieldEquiv p s) :=
    funext baseMatrixOneEquiv_apply
  rw [this]
  exact (continuous_matrixOneRingEquiv ℚ_[p]).comp continuous_baseFieldEquiv

/-- The inverse of `baseMatrixOneEquiv` is continuous. -/
theorem continuous_baseMatrixOneEquiv_symm :
    Continuous ((baseMatrixOneEquiv (p := p)).symm : Matrix (Fin 1) (Fin 1) ℚ_[p] →
      BaseField p) := by
  have : ((baseMatrixOneEquiv (p := p)).symm : Matrix (Fin 1) (Fin 1) ℚ_[p] → BaseField p) =
      fun M => (baseFieldEquiv p).symm (M 0 0) :=
    funext baseMatrixOneEquiv_symm_apply'
  rw [this]
  exact continuous_baseFieldEquiv_symm.comp ((continuous_apply 0).comp (continuous_apply 0))

/-- The centralizer of a point of `GL_1(ℚ_p)` (all of `GL_1(ℚ_p)`) as the unit group of the
chart's base field `ℚ_p`. -/
def multiplierCentralizerUnitsEquiv (y₁ : GeneralLinear 1 (PadicField.rational p).Carrier) :
    glCentralizer y₁ ≃ₜ* (BaseField p)ˣ where
  toFun g := Units.map (baseMatrixOneEquiv (p := p)).symm.toMonoidHom g.1
  invFun u := ⟨Units.map (baseMatrixOneEquiv (p := p)).toMonoidHom u, by
    rw [glCentralizer_rankOne]
    trivial⟩
  left_inv g := Subtype.ext (Units.ext ((baseMatrixOneEquiv (p := p)).apply_symm_apply _))
  right_inv u := Units.ext ((baseMatrixOneEquiv (p := p)).symm_apply_apply _)
  map_mul' a b := map_mul _ _ _
  continuous_toFun := by
    have hid : @Continuous (GeneralLinear 1 (PadicField.rational p).Carrier)
        (GeneralLinear 1 ℚ_[p]) ((PadicField.rational p).canonicalGeneralLinearTopology 1) _ id :=
      continuous_id_of_le (rationalGeneralLinear_topology_eq 1).le
    have hm := continuous_baseMatrixOneEquiv_symm (p := p)
    have hu : Continuous (Units.map (baseMatrixOneEquiv (p := p)).symm.toMonoidHom :
        GeneralLinear 1 ℚ_[p] → (BaseField p)ˣ) :=
      Units.continuous_iff.2 ⟨hm.comp Units.continuous_val, hm.comp Units.continuous_coe_inv⟩
    exact (hu.comp hid).comp continuous_subtype_val
  continuous_invFun := by
    have hid : @Continuous (GeneralLinear 1 ℚ_[p])
        (GeneralLinear 1 (PadicField.rational p).Carrier) _
        ((PadicField.rational p).canonicalGeneralLinearTopology 1) id :=
      continuous_id_of_le (rationalGeneralLinear_topology_eq 1).ge
    have hm := continuous_baseMatrixOneEquiv (p := p)
    have hu : Continuous (Units.map (baseMatrixOneEquiv (p := p)).toMonoidHom :
        (BaseField p)ˣ → GeneralLinear 1 ℚ_[p]) :=
      Units.continuous_iff.2 ⟨hm.comp Units.continuous_val, hm.comp Units.continuous_coe_inv⟩
    exact continuous_induced_rng.2 (hid.comp hu)

end Multiplier


section OrdinaryFactor

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]

attribute [local instance] padicFieldCharZero

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] baseField_properSpace

/-- `ℚ_p` acts on the canonical copy of `K_w` through the completion map. -/
local instance splitPlaceFieldBaseAlgebraO (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Algebra (BaseField p) (splitPlaceField w).Carrier :=
  (FiniteExtension.completionMap (rationalPrimePlace p) w.1).toAlgebra

variable (c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)) (h : IsSplitAbovePrime E K p)

/-- The commutant of the coordinate of `x` at an upper place `w`, for the canonical copy of
`K_w`, is the upper commutant of `x`. -/
def factorUpperCommutantEquiv (x : LocalPoints σ (rationalPrimePlace p))
    (w : UpperPlace E K p) :
    factorCommutant w.1 ((baseCoordinates c h x).1 w) ≃ₐ[BaseField p] upperCommutant c h x w where
  toFun Y := ⟨(Y : Matrix (Fin (r + 1)) (Fin (r + 1)) (splitPlaceField w.1).Carrier), Y.2⟩
  invFun Y := ⟨(Y : Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.1.adicCompletion K)), Y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- `factorUpperCommutantEquiv` is the identity on matrices. -/
theorem factorUpperCommutantEquiv_val (x : LocalPoints σ (rationalPrimePlace p))
    (w : UpperPlace E K p) (Y : factorCommutant w.1 ((baseCoordinates c h x).1 w)) :
    ((factorUpperCommutantEquiv c h x w Y : upperCommutant c h x w) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.1.adicCompletion K)) =
      (Y : Matrix (Fin (r + 1)) (Fin (r + 1)) (splitPlaceField w.1).Carrier) :=
  rfl

/-- The identification of commutants is an isometry for the trace forms. -/
theorem upperCommutantTraceForm_factorUpperCommutantEquiv
    (x : LocalPoints σ (rationalPrimePlace p)) (w : UpperPlace E K p)
    (Y Y' : factorCommutant w.1 ((baseCoordinates c h x).1 w)) :
    upperCommutantTraceForm c h x w (factorUpperCommutantEquiv c h x w Y)
        (factorUpperCommutantEquiv c h x w Y') =
      factorCommutantTraceForm w.1 ((baseCoordinates c h x).1 w) Y Y' :=
  rfl

/-- The value of `factorCentralizerUnitsEquiv`: the matrix itself. -/
theorem factorCentralizerUnitsEquiv_val (w : FinitePlacesAbove K (rationalPrimePlace p))
    (y : GeneralLinear (r + 1) (splitPlaceField w).Carrier) (g : glCentralizer y) :
    (((factorCentralizerUnitsEquiv w y g : (factorCommutant w y)ˣ) : factorCommutant w y) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) (splitPlaceField w).Carrier) =
      ((g : GeneralLinear (r + 1) (splitPlaceField w).Carrier) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) (splitPlaceField w).Carrier) := by
  have h1 := Langlands.CentralSimple.elementCentralizerUnits_val (F := BaseField p) y
    (factorCentralizerUnitsEquiv w y g)
  have h2 : Langlands.CentralSimple.elementCentralizerUnits (F := BaseField p) y
      (factorCentralizerUnitsEquiv w y g) =
      MulEquiv.subgroupCongr (glCentralizer_eq_centralizer y) g := by
    unfold factorCentralizerUnitsEquiv
    rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rw [h2] at h1
  exact (congrArg Units.val h1).symm

/-- `factorCentralizerUnitsEquiv` is continuous. -/
theorem continuous_factorCentralizerUnitsEquiv (w : FinitePlacesAbove K (rationalPrimePlace p))
    (y : GeneralLinear (r + 1) (splitPlaceField w).Carrier) :
    Continuous (factorCentralizerUnitsEquiv w y) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_induced_rng.2 ?_
    refine (Units.continuous_val.comp continuous_subtype_val).congr fun g => ?_
    exact (factorCentralizerUnitsEquiv_val w y g).symm
  · refine continuous_induced_rng.2 ?_
    refine (Units.continuous_val.comp (continuous_subtype_val.comp continuous_inv)).congr
      fun g => ?_
    change _ = (((factorCentralizerUnitsEquiv w y g)⁻¹ : (factorCommutant w y)ˣ) :
      factorCommutant w y).1
    rw [← map_inv, factorCentralizerUnitsEquiv_val]
    rfl

/-- The inverse of `factorCentralizerUnitsEquiv` is continuous. -/
theorem continuous_factorCentralizerUnitsEquiv_symm
    (w : FinitePlacesAbove K (rationalPrimePlace p))
    (y : GeneralLinear (r + 1) (splitPlaceField w).Carrier) :
    Continuous (factorCentralizerUnitsEquiv w y).symm := by
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · refine (continuous_subtype_val.comp Units.continuous_val).congr fun u => ?_
    have := factorCentralizerUnitsEquiv_val w y ((factorCentralizerUnitsEquiv w y).symm u)
    rw [MulEquiv.apply_symm_apply] at this
    exact this
  · refine (continuous_subtype_val.comp Units.continuous_coe_inv).congr fun u => ?_
    have := factorCentralizerUnitsEquiv_val w y ((factorCentralizerUnitsEquiv w y).symm u⁻¹)
    rw [MulEquiv.apply_symm_apply, map_inv] at this
    exact this

/-- The centralizer of the coordinate of `x` at `w` as the unit group of the upper commutant of
`x`. -/
def upperCentralizerUnitsEquiv (x : LocalPoints σ (rationalPrimePlace p)) (w : UpperPlace E K p) :
    glCentralizer ((baseCoordinates c h x).1 w) ≃ₜ* (upperCommutant c h x w)ˣ :=
  have := isModuleTopology_factorCommutant (r := r) w.1 ((baseCoordinates c h x).1 w)
  have := isModuleTopology_upperCommutant c h x w
  have hι : Continuous (factorUpperCommutantEquiv c h x w) :=
    IsModuleTopology.continuous_of_linearMap (factorUpperCommutantEquiv c h x w).toLinearMap
  have hι' : Continuous (factorUpperCommutantEquiv c h x w).symm :=
    IsModuleTopology.continuous_of_linearMap
      (factorUpperCommutantEquiv c h x w).symm.toLinearMap
  { toMulEquiv := (factorCentralizerUnitsEquiv w.1 ((baseCoordinates c h x).1 w)).trans
      (Units.mapEquiv (factorUpperCommutantEquiv c h x w).toMulEquiv)
    continuous_toFun :=
      (unitsHomeomorphOfRingEquiv (factorUpperCommutantEquiv c h x w).toRingEquiv hι
        hι').continuous.comp (continuous_factorCentralizerUnitsEquiv w.1 _)
    continuous_invFun :=
      (continuous_factorCentralizerUnitsEquiv_symm w.1 _).comp
        (unitsHomeomorphOfRingEquiv (factorUpperCommutantEquiv c h x w).toRingEquiv hι
          hι').symm.continuous }

/-- The value of `upperCentralizerUnitsEquiv`: the matrix itself. -/
theorem upperCentralizerUnitsEquiv_val (x : LocalPoints σ (rationalPrimePlace p))
    (w : UpperPlace E K p) (g : glCentralizer ((baseCoordinates c h x).1 w)) :
    (((upperCentralizerUnitsEquiv c h x w g : (upperCommutant c h x w)ˣ) :
        upperCommutant c h x w) : Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.1.adicCompletion K)) =
      ((g : GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) (splitPlaceField w.1).Carrier) :=
  factorCentralizerUnitsEquiv_val w.1 _ g

/-- Membership in the centralizer of `x`, in the coordinates `baseCoordinates`. -/
theorem mem_twistedCentralizer_id_iff_baseCoordinates (x g : LocalPoints σ (rationalPrimePlace p)) :
    g ∈ twistedCentralizer (MonoidHom.id _) x ↔
      (∀ w, (baseCoordinates c h g).1 w ∈ glCentralizer ((baseCoordinates c h x).1 w)) ∧
        (baseCoordinates c h g).2 ∈ glCentralizer (baseCoordinates c h x).2 := by
  simp only [mem_twistedCentralizer, MonoidHom.id_apply]
  rw [← (baseCoordinates c h).injective.eq_iff, map_mul, map_mul, map_inv, Prod.ext_iff,
    funext_iff]
  rfl

/-- The centralizer of `x` in the coordinates `baseCoordinates`: the product of the centralizers
of the coordinates. -/
def ordinaryCentralizerCoordinates (x : LocalPoints σ (rationalPrimePlace p)) :
    twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x ≃ₜ*
      (∀ w : UpperPlace E K p, glCentralizer ((baseCoordinates c h x).1 w)) ×
        glCentralizer (baseCoordinates c h x).2 where
  toFun g := (fun w => ⟨(baseCoordinates c h g.1).1 w,
      ((mem_twistedCentralizer_id_iff_baseCoordinates c h x g.1).1 g.2).1 w⟩,
    ⟨(baseCoordinates c h g.1).2, ((mem_twistedCentralizer_id_iff_baseCoordinates c h x g.1).1 g.2).2⟩)
  invFun a := ⟨(baseCoordinates c h).symm (fun w => (a.1 w).1, a.2.1),
    (mem_twistedCentralizer_id_iff_baseCoordinates c h x _).2 (by
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact ⟨fun w => (a.1 w).2, a.2.2⟩)⟩
  left_inv g := Subtype.ext (by
    change (baseCoordinates c h).symm ((baseCoordinates c h g.1).1, (baseCoordinates c h g.1).2) = _
    rw [Prod.mk.eta, ContinuousMulEquiv.symm_apply_apply])
  right_inv a := by
    refine Prod.ext (funext fun w => Subtype.ext ?_) (Subtype.ext ?_)
    · change ((baseCoordinates c h) ((baseCoordinates c h).symm _)).1 w = _
      rw [ContinuousMulEquiv.apply_symm_apply]
    · change ((baseCoordinates c h) ((baseCoordinates c h).symm _)).2 = _
      rw [ContinuousMulEquiv.apply_symm_apply]
  map_mul' g g' := by
    refine Prod.ext (funext fun w => Subtype.ext ?_) (Subtype.ext ?_)
    · change (baseCoordinates c h (g.1 * g'.1)).1 w = _
      rw [map_mul]
      rfl
    · change (baseCoordinates c h (g.1 * g'.1)).2 = _
      rw [map_mul]
      rfl
  continuous_toFun := by
    have hc : Continuous fun g : twistedCentralizer
        (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x => baseCoordinates c h g.1 :=
      (baseCoordinates c h).continuous.comp continuous_subtype_val
    exact (continuous_pi fun w => ((continuous_apply w).comp (continuous_fst.comp hc)).subtype_mk
      _).prodMk ((continuous_snd.comp hc).subtype_mk _)
  continuous_invFun := by
    refine (((baseCoordinates c h).symm.continuous.comp ?_).subtype_mk _)
    exact (continuous_pi fun w => continuous_subtype_val.comp
      ((continuous_apply w).comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)

/-- The product decomposition of the unit group of `C_x` and the coordinate decomposition of the
centralizer of `x` are compatible. -/
theorem chartCentralizerUnitsProdEquiv_chartCentralizerEquiv
    (x : LocalPoints σ (rationalPrimePlace p))
    (g : twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x) :
    chartCentralizerUnitsProdEquiv c h x (chartCentralizerEquiv c h x g) =
      ((fun w => upperCentralizerUnitsEquiv c h x w ((ordinaryCentralizerCoordinates c h x g).1 w)),
        multiplierCentralizerUnitsEquiv _ (ordinaryCentralizerCoordinates c h x g).2) := by
  refine Prod.ext (funext fun w => Units.ext (Subtype.ext ?_)) (Units.ext ?_)
  · rw [upperCentralizerUnitsEquiv_val]
    rfl
  · change ((g.1.1.2 : (BaseField p)ˣ) : BaseField p) =
      (baseMatrixOneEquiv (p := p)).symm (baseMatrixOneEquiv (p := p) (g.1.1.2 : BaseField p))
    rw [RingEquiv.symm_apply_apply]

/-- The length of `C_x` over itself: the sum of the lengths of the commutants of the coordinates
of `x`, plus one for the multiplier. -/
theorem length_chartCentralizerAlgebra (x : LocalPoints σ (rationalPrimePlace p)) :
    Module.length (chartCentralizerAlgebra c h x) (chartCentralizerAlgebra c h x) =
      (∑ w : UpperPlace E K p, Module.length (factorCommutant w.1 ((baseCoordinates c h x).1 w))
        (factorCommutant w.1 ((baseCoordinates c h x).1 w))) + 1 := by
  rw [length_self_eq_of_ringEquiv (chartCentralizerProdEquiv c h x).toRingEquiv,
    length_self_pi_prod, length_self_field]
  congr 1

/-- The product decomposition of the unit group of `C_x`, as a homeomorphism. -/
def chartCentralizerUnitsProdHomeomorph (x : LocalPoints σ (rationalPrimePlace p)) :
    (chartCentralizerAlgebra c h x)ˣ ≃ₜ
      (∀ w : UpperPlace E K p, (upperCommutant c h x w)ˣ) × (BaseField p)ˣ :=
  have := isModuleTopology_chartCentralizerAlgebra c h x
  have : IsModuleTopology (BaseField p)
      ((∀ w : UpperPlace E K p, upperCommutant c h x w) × BaseField p) :=
    have := isModuleTopology_upperCommutant c h x
    inferInstance
  have hR : Continuous (chartCentralizerProdEquiv c h x) :=
    IsModuleTopology.continuous_of_linearMap (chartCentralizerProdEquiv c h x).toLinearMap
  have hR' : Continuous (chartCentralizerProdEquiv c h x).symm :=
    IsModuleTopology.continuous_of_linearMap (chartCentralizerProdEquiv c h x).symm.toLinearMap
  (unitsHomeomorphOfRingEquiv (chartCentralizerProdEquiv c h x).toRingEquiv hR hR').trans
    (Homeomorph.prodUnits.trans
      (Homeomorph.prodCongr ContinuousMulEquiv.piUnits.toHomeomorph (Homeomorph.refl _)))

/-- `chartCentralizerUnitsProdHomeomorph` is `chartCentralizerUnitsProdEquiv`. -/
theorem chartCentralizerUnitsProdHomeomorph_apply (x : LocalPoints σ (rationalPrimePlace p))
    (u : (chartCentralizerAlgebra c h x)ˣ) :
    chartCentralizerUnitsProdHomeomorph c h x u = chartCentralizerUnitsProdEquiv c h x u :=
  rfl

/-- The factor trace forms of a nondegenerate trace form on `C_x` are nondegenerate. -/
theorem upperCommutantTraceForm_nondegenerate (x : LocalPoints σ (rationalPrimePlace p))
    (hnd : (chartCentralizerTraceForm c h x).Nondegenerate) :
    (∀ w, (upperCommutantTraceForm c h x w).Nondegenerate) ∧
      (baseFieldMulForm p).Nondegenerate := by
  classical
  let B' : LinearMap.BilinForm (BaseField p)
      ((∀ w : UpperPlace E K p, upperCommutant c h x w) × BaseField p) :=
    prodBilinForm (piBilinForm (upperCommutantTraceForm c h x)) (baseFieldMulForm p)
  let eL := (chartCentralizerProdEquiv c h x).toLinearEquiv
  have he : ∀ v v', B' (eL v) (eL v') = chartCentralizerTraceForm c h x v v' := fun v v' => by
    rw [prodBilinForm_apply, piBilinForm_apply]
    exact (chartCentralizerTraceForm_eq_sum c h x v v').symm
  have hsw := upperCommutantTraceForm_isSymm c h x
  have hsm := baseFieldMulForm_isSymm (p := p)
  have hspi := piBilinForm_isSymm hsw
  have hnd' : B'.Nondegenerate := nondegenerate_of_isometry (chartCentralizerTraceForm_isSymm c h x)
    (prodBilinForm_isSymm hspi hsm) hnd eL he
  obtain ⟨hndpi, hndm⟩ := nondegenerate_of_prodBilinForm hspi hsm hnd'
  exact ⟨nondegenerate_of_piBilinForm hsw hndpi, hndm⟩

local instance subgroupBorelSpaceO {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

local instance padicGeneralLinearSecondCountableO (F : PadicField.{uU} p) (m : ℕ) :
    SecondCountableTopology (GeneralLinear m F.Carrier) :=
  padicGeneralLinear_secondCountable F m

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The ordinary self-dual centralizer measure in coordinates.** Assume `SelfDualPiStatement`
and that the trace form on `C_x` is nondegenerate. If `mx` is carried to `l` times the unit
Haar measure of the self-dual measure on `C_x`, then `mx` is `l` times the transport, by the
coordinates of the centralizer of `x`, of the product of the pullbacks of the factor unit Haar
measures by `upperCentralizerUnitsEquiv` and `multiplierCentralizerUnitsEquiv`. -/
theorem eq_smul_map_ordinaryCentralizerCoordinates_symm (hPi : SelfDualPiStatement.{0, v, v, 0})
    (ψ : UnitaryAdditiveCharacter (BaseField p)) (x : LocalPoints σ (rationalPrimePlace p))
    (hnd : (chartCentralizerTraceForm c h x).Nondegenerate)
    (mx : Measure (twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x))
    (l : ENNReal)
    [MeasurableSpace (chartCentralizerAlgebra c h x)] [BorelSpace (chartCentralizerAlgebra c h x)]
    [MeasurableSpace (chartCentralizerAlgebra c h x)ˣ]
    [BorelSpace (chartCentralizerAlgebra c h x)ˣ]
    [∀ w, MeasurableSpace (upperCommutant c h x w)] [∀ w, BorelSpace (upperCommutant c h x w)]
    [∀ w, MeasurableSpace (upperCommutant c h x w)ˣ]
    [∀ w, BorelSpace (upperCommutant c h x w)ˣ]
    [MeasurableSpace (BaseField p)] [BorelSpace (BaseField p)]
    [MeasurableSpace (BaseField p)ˣ] [BorelSpace (BaseField p)ˣ]
    (hx : mx.map (chartCentralizerEquiv c h x) =
      l • unitHaarOfAdditive (chartCentralizerAlgebra c h x)
        (pairingSelfDualMeasure ψ (chartCentralizerTraceForm c h x))) :
    letI : ∀ w, IsTopologicalRing (upperCommutant c h x w) := fun w =>
      inferInstanceAs (IsTopologicalRing (upperCommutant c h x w).toSubring)
    letI : ∀ w, LocallyCompactSpace (upperCommutant c h x w) := fun w =>
      have := isModuleTopology_upperCommutant c h x w
      have := baseField_locallyCompactSpace p
      (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperCommutant c h x w)).1
    letI : LocallyCompactSpace (BaseField p) := baseField_locallyCompactSpace p
    mx = l • ((Measure.pi fun w => (unitHaarOfAdditive (upperCommutant c h x w)
        (pairingSelfDualMeasure ψ (upperCommutantTraceForm c h x w))).map
          (upperCentralizerUnitsEquiv c h x w).symm).prod
      ((unitHaarOfAdditive (BaseField p) (pairingSelfDualMeasure ψ (baseFieldMulForm p))).map
        (multiplierCentralizerUnitsEquiv (baseCoordinates c h x).2).symm)).map
          (ordinaryCentralizerCoordinates c h x).symm := by
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  have := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  have hU := map_unitHaar_chartCentralizerUnitsProdEquiv c h hPi ψ x hnd
  have := isModuleTopology_upperCommutant c h x
  have : ∀ w, IsTopologicalRing (upperCommutant c h x w) := fun w =>
    inferInstanceAs (IsTopologicalRing (upperCommutant c h x w).toSubring)
  have : ∀ w, IsTopologicalAddGroup (upperCommutant c h x w) := fun w => inferInstance
  have := baseField_locallyCompactSpace p
  have : ∀ w, LocallyCompactSpace (upperCommutant c h x w) := fun w =>
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperCommutant c h x w)).1
  have : ∀ w, FiniteDimensional (BaseField p) (upperCommutant c h x w) := fun w =>
    FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (upperCommutant c h x w))
  have : ∀ w, IsFiniteDimensionalOverLocalField (BaseField p) (upperCommutant c h x w) :=
    fun w => ⟨inferInstance, inferInstance⟩
  have : IsFiniteDimensionalOverLocalField (BaseField p) (BaseField p) :=
    ⟨inferInstance, inferInstance⟩
  have : ∀ w, SecondCountableTopology (upperCommutant c h x w) := fun w =>
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have : SecondCountableTopology (BaseField p) :=
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have hvalw := fun w => Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := upperCommutant c h x w)
  have hvalm := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := BaseField p)
  have : ∀ w, SecondCountableTopology (upperCommutant c h x w)ˣ := fun w =>
    (hvalw w).isEmbedding.secondCountableTopology
  have : SecondCountableTopology (BaseField p)ˣ := hvalm.isEmbedding.secondCountableTopology
  have : ∀ w, LocallyCompactSpace (upperCommutant c h x w)ˣ := fun w =>
    (hvalw w).locallyCompactSpace
  have : LocallyCompactSpace (BaseField p)ˣ := hvalm.locallyCompactSpace
  have hsw := upperCommutantTraceForm_isSymm c h x
  have hsm := baseFieldMulForm_isSymm (p := p)
  obtain ⟨hndw, hndm⟩ := upperCommutantTraceForm_nondegenerate c h x hnd
  have : ∀ w, (pairingSelfDualMeasure ψ (upperCommutantTraceForm c h x w)).IsAddHaarMeasure :=
    fun w => isAddHaarMeasure_selfDualMeasure
      (isSelfDualBicharacter_pairingCharacter ψ (hsw w) (hndw w))
  have : (pairingSelfDualMeasure ψ (baseFieldMulForm p)).IsAddHaarMeasure :=
    isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ hsm hndm)
  have : ∀ w, (unitHaarOfAdditive (upperCommutant c h x w)
      (pairingSelfDualMeasure ψ (upperCommutantTraceForm c h x w))).IsHaarMeasure := fun w =>
    isHaarMeasure_unitHaarOfAdditive (F := BaseField p) _
  have : (unitHaarOfAdditive (BaseField p)
      (pairingSelfDualMeasure ψ (baseFieldMulForm p))).IsHaarMeasure :=
    isHaarMeasure_unitHaarOfAdditive (F := BaseField p) _
  have : ∀ w, SigmaFinite (unitHaarOfAdditive (upperCommutant c h x w)
      (pairingSelfDualMeasure ψ (upperCommutantTraceForm c h x w))) := fun w => inferInstance
  have : SigmaFinite (unitHaarOfAdditive (BaseField p)
      (pairingSelfDualMeasure ψ (baseFieldMulForm p))) := inferInstance
  have : ∀ w, SecondCountableTopology (glCentralizer ((baseCoordinates c h x).1 w)) := fun w =>
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (glCentralizer (baseCoordinates c h x).2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let Ξ := (ordinaryCentralizerCoordinates c h x).toHomeomorph.toMeasurableEquiv
  let P := (chartCentralizerUnitsProdHomeomorph c h x).toMeasurableEquiv
  let φ := fun w => (upperCentralizerUnitsEquiv c h x w).toHomeomorph.toMeasurableEquiv
  let φ₂ := (multiplierCentralizerUnitsEquiv (baseCoordinates c h x).2).toHomeomorph.toMeasurableEquiv
  exact eq_smul_map_prod_of_map_eq Ξ (chartCentralizerEquiv c h x) P φ φ₂
    (chartCentralizerUnitsProdEquiv_chartCentralizerEquiv c h x) mx l _ _ _ hx hU

end OrdinaryFactor

section TwistedFactor

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing
  baseField_properSpace

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (h : IsSplitAbovePrime E K p)

local notation "L" => D.extension.field.Carrier

/-- The value of `factorTwistedCentralizerUnitsEquiv`: the matrix itself. -/
theorem factorTwistedCentralizerUnitsEquiv_val (w : FinitePlacesAbove K (rationalPrimePlace p))
    (z : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] L))
    (g : sigmaCentralizer (factorFrobeniusOver D w) (r + 1) z) :
    (((factorTwistedCentralizerUnitsEquiv D w z g : (factorTwistedCommutant D w z)ˣ) :
        factorTwistedCommutant D w z) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.adicCompletion K ⊗[BaseField p] L)) =
      ((g : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] L)) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.adicCompletion K ⊗[BaseField p] L)) :=
  rfl

/-- `factorTwistedCentralizerUnitsEquiv` is continuous. -/
theorem continuous_factorTwistedCentralizerUnitsEquiv
    (w : FinitePlacesAbove K (rationalPrimePlace p))
    (z : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] L)) :
    Continuous (factorTwistedCentralizerUnitsEquiv D w z) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_induced_rng.2 (Units.continuous_val.comp continuous_subtype_val)
  · refine continuous_induced_rng.2 ?_
    refine (Units.continuous_val.comp (continuous_subtype_val.comp continuous_inv)).congr
      fun g => ?_
    change _ = (((factorTwistedCentralizerUnitsEquiv D w z g)⁻¹ :
      (factorTwistedCommutant D w z)ˣ) : factorTwistedCommutant D w z).1
    rw [← map_inv]
    rfl

/-- The inverse of `factorTwistedCentralizerUnitsEquiv` is continuous. -/
theorem continuous_factorTwistedCentralizerUnitsEquiv_symm
    (w : FinitePlacesAbove K (rationalPrimePlace p))
    (z : GeneralLinear (r + 1) (w.1.adicCompletion K ⊗[BaseField p] L)) :
    Continuous (factorTwistedCentralizerUnitsEquiv D w z).symm := by
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · refine (continuous_subtype_val.comp Units.continuous_val).congr fun u => ?_
    have := factorTwistedCentralizerUnitsEquiv_val D w z
      ((factorTwistedCentralizerUnitsEquiv D w z).symm u)
    rw [MulEquiv.apply_symm_apply] at this
    exact this
  · refine (continuous_subtype_val.comp Units.continuous_coe_inv).congr fun u => ?_
    have := factorTwistedCentralizerUnitsEquiv_val D w z
      ((factorTwistedCentralizerUnitsEquiv D w z).symm u⁻¹)
    rw [MulEquiv.apply_symm_apply, map_inv] at this
    exact this

/-- The twisted commutant of the coordinate of `δ` at an upper place `w` is the upper twisted
commutant of `δ`. -/
def factorUpperTwistedCommutantEquiv (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    factorTwistedCommutant D w.1 ((canonicalExtensionCoordinates D h δ).1 w) ≃ₐ[BaseField p]
      upperTwistedCommutant D h δ w where
  toFun Y := ⟨(Y : Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.1.adicCompletion K ⊗[BaseField p] L)),
    Y.2⟩
  invFun Y := ⟨(Y : Matrix (Fin (r + 1)) (Fin (r + 1))
    (w.1.1.adicCompletion K ⊗[BaseField p] L)), Y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- `factorUpperTwistedCommutantEquiv` is the identity on matrices. -/
theorem factorUpperTwistedCommutantEquiv_val (δ : D.ExtensionPoints) (w : UpperPlace E K p)
    (Y : factorTwistedCommutant D w.1 ((canonicalExtensionCoordinates D h δ).1 w)) :
    ((factorUpperTwistedCommutantEquiv D h δ w Y : upperTwistedCommutant D h δ w) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.1.adicCompletion K ⊗[BaseField p] L)) =
      (Y : Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.1.adicCompletion K ⊗[BaseField p] L)) :=
  rfl

/-- The trace of `K_w ⊗[ℚ_p] L` over `ℚ_p` is the trace of `L` after `factorTrace`
(`a ⊗ s ↦ Tr_{K_w/ℚ_p}(a) s`). -/
theorem trace_tensor_eq_trace_factorTrace (w : FinitePlacesAbove K (rationalPrimePlace p))
    (a : w.1.adicCompletion K ⊗[BaseField p] L) :
    Algebra.trace (BaseField p) (w.1.adicCompletion K ⊗[BaseField p] L) a =
      Algebra.trace (BaseField p) L (factorTrace L w a) := by
  have := D.isCyclicAlgebra_extensionFrobeniusEquiv.1
  induction a using TensorProduct.inductionOn with
  | tmul a s =>
    rw [factorTrace_tmul, LinearMap.map_smul, smul_eq_mul, Algebra.trace_apply,
      Algebra.trace_apply, Algebra.trace_apply]
    have hl : Algebra.lmul (BaseField p) (w.1.adicCompletion K ⊗[BaseField p] L) (a ⊗ₜ s) =
        TensorProduct.map (Algebra.lmul (BaseField p) (w.1.adicCompletion K) a)
          (Algebra.lmul (BaseField p) L s) := by
      apply TensorProduct.ext'
      intro b t
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hl, LinearMap.trace_tensorProduct']
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

set_option maxHeartbeats 1000000 in
/-- The identification of twisted commutants is an isometry for the trace forms: the form
`[L : ℚ_p]⁻¹ Tr_{(K_w ⊗ L)/ℚ_p}(tr(X Y))` is the descent of `(Tr_{K_w/ℚ_p} ⊗ id_L)(tr(X Y))`. -/
theorem upperTwistedTraceForm_factorUpperTwistedCommutantEquiv (δ : D.ExtensionPoints)
    (w : UpperPlace E K p)
    (Y Y' : factorTwistedCommutant D w.1 ((canonicalExtensionCoordinates D h δ).1 w)) :
    upperTwistedTraceForm D h δ w (factorUpperTwistedCommutantEquiv D h δ w Y)
        (factorUpperTwistedCommutantEquiv D h δ w Y') =
      factorTwistedCommutantTraceForm D w.1 ((canonicalExtensionCoordinates D h δ).1 w) Y Y' := by
  have hcyc := D.isCyclicAlgebra_extensionFrobeniusEquiv
  have := hcyc.1
  have : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ (BaseField p)
  apply (algebraMap (BaseField p) L).injective
  have hq := algebraMap_upperTwistedTraceForm D h δ w (factorUpperTwistedCommutantEquiv D h δ w Y)
    (factorUpperTwistedCommutantEquiv D h δ w Y')
  rw [hq]
  change _ = algebraMap (BaseField p) L
    (((localDegree p θ nfun * j : ℕ) : BaseField p)⁻¹ *
      Algebra.trace (BaseField p) (w.1.1.adicCompletion K ⊗[BaseField p] L)
        (Matrix.trace ((Y : Matrix (Fin (r + 1)) (Fin (r + 1))
          (w.1.1.adicCompletion K ⊗[BaseField p] L)) * (Y' : Matrix (Fin (r + 1)) (Fin (r + 1))
          (w.1.1.adicCompletion K ⊗[BaseField p] L)))))
  rw [trace_tensor_eq_trace_factorTrace, ← factorUpperTwistedCommutantEquiv_val D h δ w Y,
    ← factorUpperTwistedCommutantEquiv_val D h δ w Y', ← hq, Algebra.trace_algebraMap,
    hcyc.2.1, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hcyc.pos.ne'), one_mul]

end TwistedFactor

section TwistedGlobal

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] splitPlaceFieldTopology extensionFieldTopology

attribute [local instance] heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup
  heckeGeneralLinearT2 heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing

attribute [local instance] matchingFactorGeneralLinearLocallyCompact matchingFactorGeneralLinearT2
  matchingFactorGeneralLinearSecondCountable

attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel

local instance twistedGlobalExtensionTopologicalRing (D' : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsTopologicalRing D'.extension.field.Carrier :=
  extension_isTopologicalRing D'

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (h : IsSplitAbovePrime E K p)

local notation "L" => D.extension.field.Carrier

/-- Membership in the twisted centralizer of `δ`, in the coordinates
`canonicalExtensionCoordinates`. -/
theorem mem_twistedCentralizer_twist_iff_canonicalExtensionCoordinates (δ g : D.ExtensionPoints) :
    g ∈ twistedCentralizer D.twist δ ↔
      (∀ w, (canonicalExtensionCoordinates D h g).1 w ∈
        twistedCentralizer
        (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom
          ((canonicalExtensionCoordinates D h δ).1 w)) ∧
        (canonicalExtensionCoordinates D h g).2 ∈
          twistedCentralizer (canonicalMultiplierTwist D) (canonicalExtensionCoordinates D h δ).2 := by
  simp only [mem_twistedCentralizer]
  rw [← (canonicalExtensionCoordinates D h).injective.eq_iff, map_mul, map_mul, map_inv,
    canonicalExtensionCoordinates_twist, Prod.ext_iff, funext_iff]
  rfl

/-- The twisted centralizer of `δ` in the coordinates `canonicalExtensionCoordinates`: the
product of the twisted centralizers of the coordinates. -/
def twistedCentralizerCoordinates (δ : D.ExtensionPoints) :
    twistedCentralizer D.twist δ ≃ₜ*
      (∀ w : UpperPlace E K p, twistedCentralizer
        (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom
          ((canonicalExtensionCoordinates D h δ).1 w)) ×
        twistedCentralizer (canonicalMultiplierTwist D) (canonicalExtensionCoordinates D h δ).2 where
  toFun g := (fun w => ⟨(canonicalExtensionCoordinates D h g.1).1 w,
      ((mem_twistedCentralizer_twist_iff_canonicalExtensionCoordinates D h δ g.1).1 g.2).1 w⟩,
    ⟨(canonicalExtensionCoordinates D h g.1).2,
      ((mem_twistedCentralizer_twist_iff_canonicalExtensionCoordinates D h δ g.1).1 g.2).2⟩)
  invFun a := ⟨(canonicalExtensionCoordinates D h).symm (fun w => (a.1 w).1, a.2.1),
    (mem_twistedCentralizer_twist_iff_canonicalExtensionCoordinates D h δ _).2 (by
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact ⟨fun w => (a.1 w).2, a.2.2⟩)⟩
  left_inv g := Subtype.ext (by
    change (canonicalExtensionCoordinates D h).symm ((canonicalExtensionCoordinates D h g.1).1,
      (canonicalExtensionCoordinates D h g.1).2) = _
    rw [Prod.mk.eta, ContinuousMulEquiv.symm_apply_apply])
  right_inv a := by
    refine Prod.ext (funext fun w => Subtype.ext ?_) (Subtype.ext ?_)
    · change ((canonicalExtensionCoordinates D h) ((canonicalExtensionCoordinates D h).symm _)).1 w
        = _
      rw [ContinuousMulEquiv.apply_symm_apply]
    · change ((canonicalExtensionCoordinates D h) ((canonicalExtensionCoordinates D h).symm _)).2
        = _
      rw [ContinuousMulEquiv.apply_symm_apply]
  map_mul' g g' := by
    refine Prod.ext (funext fun w => Subtype.ext ?_) (Subtype.ext ?_)
    · change (canonicalExtensionCoordinates D h (g.1 * g'.1)).1 w = _
      rw [map_mul]
      rfl
    · change (canonicalExtensionCoordinates D h (g.1 * g'.1)).2 = _
      rw [map_mul]
      rfl
  continuous_toFun := by
    have hc : Continuous fun g : twistedCentralizer D.twist δ =>
        canonicalExtensionCoordinates D h g.1 :=
      (canonicalExtensionCoordinates D h).continuous.comp continuous_subtype_val
    exact (continuous_pi fun w => ((continuous_apply w).comp (continuous_fst.comp hc)).subtype_mk
      _).prodMk ((continuous_snd.comp hc).subtype_mk _)
  continuous_invFun := by
    refine (((canonicalExtensionCoordinates D h).symm.continuous.comp ?_).subtype_mk _)
    exact (continuous_pi fun w => continuous_subtype_val.comp
      ((continuous_apply w).comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)

/-- The twisted centralizer of the coordinate of `δ` at `w` as the unit group of the upper
twisted commutant of `δ`. -/
def upperTwistedCentralizerUnitsEquiv (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    twistedCentralizer
        (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom
        ((canonicalExtensionCoordinates D h δ).1 w) ≃ₜ* (upperTwistedCommutant D h δ w)ˣ :=
  have := isModuleTopology_factorTwistedCommutant D w.1 ((canonicalExtensionCoordinates D h δ).1 w)
  have := isModuleTopology_upperTwistedCommutant D h δ w
  have hι : Continuous (factorUpperTwistedCommutantEquiv D h δ w) :=
    IsModuleTopology.continuous_of_linearMap (factorUpperTwistedCommutantEquiv D h δ w).toLinearMap
  have hι' : Continuous (factorUpperTwistedCommutantEquiv D h δ w).symm :=
    IsModuleTopology.continuous_of_linearMap
      (factorUpperTwistedCommutantEquiv D h δ w).symm.toLinearMap
  { toMulEquiv := (factorTwistedCentralizerUnitsEquiv D w.1
        ((canonicalExtensionCoordinates D h δ).1 w)).trans
      (Units.mapEquiv (factorUpperTwistedCommutantEquiv D h δ w).toMulEquiv)
    continuous_toFun :=
      (unitsHomeomorphOfRingEquiv (factorUpperTwistedCommutantEquiv D h δ w).toRingEquiv hι
        hι').continuous.comp (continuous_factorTwistedCentralizerUnitsEquiv D w.1 _)
    continuous_invFun :=
      (continuous_factorTwistedCentralizerUnitsEquiv_symm D w.1 _).comp
        (unitsHomeomorphOfRingEquiv (factorUpperTwistedCommutantEquiv D h δ w).toRingEquiv hι
          hι').symm.continuous }

/-- The multiplier part of `C'_δ` is `ℚ_p`: the Frobenius fixed elements of `L`. -/
theorem mem_multiplierTwistedAlgebra_iff (δ : D.ExtensionPoints) (t : L) :
    t ∈ multiplierTwistedAlgebra D h δ ↔ D.extensionFrobeniusEquiv t = t := by
  rw [mem_twistedCentralizerSubalgebra, mul_comm t]
  exact ⟨fun ht => mul_left_cancel₀ (Units.ne_zero _) ht, fun ht => by rw [ht]⟩

/-- The multiplier part of `C'_δ` as the base field `ℚ_p`. -/
def multiplierTwistedFieldEquiv (δ : D.ExtensionPoints) :
    BaseField p ≃ₐ[BaseField p] multiplierTwistedAlgebra D h δ :=
  AlgEquiv.ofBijective
    ((Algebra.ofId (BaseField p) L).codRestrict (multiplierTwistedAlgebra D h δ) fun s =>
      (mem_multiplierTwistedAlgebra_iff D h δ _).2 (AlgEquiv.commutes _ s))
    ⟨fun s t hst => (algebraMap (BaseField p) L).injective (congrArg Subtype.val hst),
      fun t => by
        obtain ⟨s, hs⟩ := D.isCyclicAlgebra_extensionFrobeniusEquiv.2.2.2.2 t
          ((mem_multiplierTwistedAlgebra_iff D h δ t).1 t.2)
        exact ⟨s, Subtype.ext hs⟩⟩

/-- `multiplierTwistedFieldEquiv` is the structure map `ℚ_p → L`. -/
theorem multiplierTwistedFieldEquiv_val (δ : D.ExtensionPoints) (s : BaseField p) :
    ((multiplierTwistedFieldEquiv D h δ s : multiplierTwistedAlgebra D h δ) : L) =
      algebraMap (BaseField p) L s :=
  rfl

/-- `multiplierTwistedFieldEquiv` is an isometry for the product forms. -/
theorem multiplierTwistedTraceForm_multiplierTwistedFieldEquiv (δ : D.ExtensionPoints)
    (s t : BaseField p) :
    multiplierTwistedTraceForm D h δ (multiplierTwistedFieldEquiv D h δ s)
        (multiplierTwistedFieldEquiv D h δ t) = baseFieldMulForm p s t := by
  apply (algebraMap (BaseField p) L).injective
  rw [algebraMap_multiplierTwistedTraceForm, multiplierTwistedFieldEquiv_val,
    multiplierTwistedFieldEquiv_val]
  change _ = algebraMap (BaseField p) L (s * t)
  rw [map_mul]

/-- The twisted centralizer of the multiplier coordinate of `δ`, as the unit group of the
multiplier part of `C'_δ`, through an isomorphism `Ψ` with the centralizer of a point of
`GL_1(ℚ_p)`. -/
def multiplierTwistedCentralizerUnitsEquiv (δ : D.ExtensionPoints)
    {y₁ : GeneralLinear 1 (PadicField.rational p).Carrier}
    (Ψ : twistedCentralizer (MonoidHom.id _) y₁ ≃ₜ*
      twistedCentralizer (canonicalMultiplierTwist D) (canonicalExtensionCoordinates D h δ).2) :
    twistedCentralizer (canonicalMultiplierTwist D) (canonicalExtensionCoordinates D h δ).2 ≃ₜ*
      (multiplierTwistedAlgebra D h δ)ˣ :=
  have := isModuleTopology_multiplierTwistedAlgebra D h δ
  have : IsModuleTopology (BaseField p) (BaseField p) := inferInstance
  have hκ : Continuous (multiplierTwistedFieldEquiv D h δ) :=
    IsModuleTopology.continuous_of_linearMap (multiplierTwistedFieldEquiv D h δ).toLinearMap
  have hκ' : Continuous (multiplierTwistedFieldEquiv D h δ).symm :=
    IsModuleTopology.continuous_of_linearMap (multiplierTwistedFieldEquiv D h δ).symm.toLinearMap
  Ψ.symm.trans ((multiplierCentralizerUnitsEquiv y₁).trans
    { toMulEquiv := Units.mapEquiv (multiplierTwistedFieldEquiv D h δ).toMulEquiv
      continuous_toFun := (unitsHomeomorphOfRingEquiv
        (multiplierTwistedFieldEquiv D h δ).toRingEquiv hκ hκ').continuous
      continuous_invFun := (unitsHomeomorphOfRingEquiv
        (multiplierTwistedFieldEquiv D h δ).toRingEquiv hκ hκ').symm.continuous })

/-- The product decomposition of the unit group of `C'_δ`, as a homeomorphism. -/
def twistedChartCentralizerUnitsProdHomeomorph (δ : D.ExtensionPoints) :
    (twistedChartCentralizerAlgebra D h δ)ˣ ≃ₜ
      (∀ w : UpperPlace E K p, (upperTwistedCommutant D h δ w)ˣ) ×
        (multiplierTwistedAlgebra D h δ)ˣ :=
  have := isModuleTopology_twistedChartCentralizerAlgebra D h δ
  have : IsModuleTopology (BaseField p)
      ((∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w) × multiplierTwistedAlgebra D h δ) :=
    have := isModuleTopology_upperTwistedCommutant D h δ
    have := isModuleTopology_multiplierTwistedAlgebra D h δ
    inferInstance
  have hR : Continuous (twistedChartCentralizerProdEquiv D h δ) :=
    IsModuleTopology.continuous_of_linearMap (twistedChartCentralizerProdEquiv D h δ).toLinearMap
  have hR' : Continuous (twistedChartCentralizerProdEquiv D h δ).symm :=
    IsModuleTopology.continuous_of_linearMap
      (twistedChartCentralizerProdEquiv D h δ).symm.toLinearMap
  (unitsHomeomorphOfRingEquiv (twistedChartCentralizerProdEquiv D h δ).toRingEquiv hR hR').trans
    (Homeomorph.prodUnits.trans
      (Homeomorph.prodCongr ContinuousMulEquiv.piUnits.toHomeomorph (Homeomorph.refl _)))

/-- `twistedChartCentralizerUnitsProdHomeomorph` is `twistedChartCentralizerUnitsProdEquiv`. -/
theorem twistedChartCentralizerUnitsProdHomeomorph_apply (δ : D.ExtensionPoints)
    (u : (twistedChartCentralizerAlgebra D h δ)ˣ) :
    twistedChartCentralizerUnitsProdHomeomorph D h δ u = twistedChartCentralizerUnitsProdEquiv D h δ u :=
  rfl

/-- The value of `multiplierTwistedCentralizerUnitsEquiv`: the entry of the `1 × 1` matrix. -/
theorem multiplierTwistedCentralizerUnitsEquiv_val (δ : D.ExtensionPoints)
    {y₁ : GeneralLinear 1 (PadicField.rational p).Carrier}
    (Ψ : twistedCentralizer (MonoidHom.id _) y₁ ≃ₜ*
      twistedCentralizer (canonicalMultiplierTwist D) (canonicalExtensionCoordinates D h δ).2)
    (hΨ : ∀ t, ((Ψ t : CanonicalMultiplierGroup D) : GeneralLinear 1 L) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] L)
        (t : GeneralLinear 1 (PadicField.rational p).Carrier))
    (s : twistedCentralizer (canonicalMultiplierTwist D) (canonicalExtensionCoordinates D h δ).2) :
    (((multiplierTwistedCentralizerUnitsEquiv D h δ Ψ s : (multiplierTwistedAlgebra D h δ)ˣ) :
        multiplierTwistedAlgebra D h δ) : L) =
      Units.val (α := Matrix (Fin 1) (Fin 1) L) (s : CanonicalMultiplierGroup D) 0 0 := by
  have h0 := hΨ (Ψ.symm s)
  rw [ContinuousMulEquiv.apply_symm_apply] at h0
  have h1 := congrArg (fun M : GeneralLinear 1 L => (M : Matrix (Fin 1) (Fin 1) L) 0 0) h0
  rw [show Units.val (α := Matrix (Fin 1) (Fin 1) L) (s : CanonicalMultiplierGroup D) 0 0 =
    _ from h1]
  change algebraMap (BaseField p) L ((baseMatrixOneEquiv (p := p)).symm _) = _
  rw [baseMatrixOneEquiv_symm_apply']
  exact congrArg (fun f : ℚ_[p] →+* L => f _) D.algebraMap_baseField_comp

/-- The product decomposition of the unit group of `C'_δ` and the coordinate decomposition of the
twisted centralizer of `δ` are compatible, for an isomorphism `Ψ` of the multiplier centralizers
by scalar extension. -/
theorem twistedChartCentralizerUnitsProdEquiv_twistedChartCentralizerEquiv (δ : D.ExtensionPoints)
    {y₁ : GeneralLinear 1 (PadicField.rational p).Carrier}
    (Ψ : twistedCentralizer (MonoidHom.id _) y₁ ≃ₜ*
      twistedCentralizer (canonicalMultiplierTwist D) (canonicalExtensionCoordinates D h δ).2)
    (hΨ : ∀ t, ((Ψ t : CanonicalMultiplierGroup D) : GeneralLinear 1 L) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] L)
        (t : GeneralLinear 1 (PadicField.rational p).Carrier))
    (g : twistedCentralizer D.twist δ) :
    twistedChartCentralizerUnitsProdEquiv D h δ (twistedChartCentralizerEquiv D h δ g) =
      ((fun w => upperTwistedCentralizerUnitsEquiv D h δ w
          ((twistedCentralizerCoordinates D h δ g).1 w)),
        multiplierTwistedCentralizerUnitsEquiv D h δ Ψ (twistedCentralizerCoordinates D h δ g).2) := by
  refine Prod.ext (funext fun w => Units.ext (Subtype.ext ?_)) (Units.ext (Subtype.ext ?_))
  · rfl
  · rw [multiplierTwistedCentralizerUnitsEquiv_val D h δ Ψ hΨ]
    change ((g : D.ExtensionPoints).1.2 : L) = Matrix.scalar (Fin 1) ((g : D.ExtensionPoints).1.2 : L) 0 0
    simp

/-- The factor trace forms of a nondegenerate trace form on `C'_δ` are nondegenerate. -/
theorem upperTwistedTraceForm_nondegenerate (δ : D.ExtensionPoints)
    (hnd : (twistedChartCentralizerTraceForm D h δ).Nondegenerate) :
    (∀ w, (upperTwistedTraceForm D h δ w).Nondegenerate) ∧
      (multiplierTwistedTraceForm D h δ).Nondegenerate := by
  classical
  let B' : LinearMap.BilinForm (BaseField p)
      ((∀ w : UpperPlace E K p, upperTwistedCommutant D h δ w) × multiplierTwistedAlgebra D h δ) :=
    prodBilinForm (piBilinForm (upperTwistedTraceForm D h δ)) (multiplierTwistedTraceForm D h δ)
  let eL := (twistedChartCentralizerProdEquiv D h δ).toLinearEquiv
  have he : ∀ v v', B' (eL v) (eL v') = twistedChartCentralizerTraceForm D h δ v v' :=
    fun v v' => by
      rw [prodBilinForm_apply, piBilinForm_apply]
      exact (twistedChartCentralizerTraceForm_eq_sum D h δ v v').symm
  have hsw := upperTwistedTraceForm_isSymm D h δ
  have hsm := multiplierTwistedTraceForm_isSymm D h δ
  have hspi := piBilinForm_isSymm hsw
  have hnd' : B'.Nondegenerate := nondegenerate_of_isometry
    (twistedChartCentralizerTraceForm_isSymm D h δ) (prodBilinForm_isSymm hspi hsm) hnd eL he
  obtain ⟨hndpi, hndm⟩ := nondegenerate_of_prodBilinForm hspi hsm hnd'
  exact ⟨nondegenerate_of_piBilinForm hsw hndpi, hndm⟩

local instance subgroupBorelSpaceT {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The twisted self-dual centralizer measure in coordinates.** Assume `SelfDualPiStatement`
and that the trace form on `C'_δ` is nondegenerate. If `md` is carried to `l` times the unit
Haar measure of the self-dual measure on `C'_δ`, then `md` is `l` times the transport, by the
coordinates of the twisted centralizer of `δ`, of the product of the pullbacks of the factor unit
Haar measures by `upperTwistedCentralizerUnitsEquiv` and `multiplierTwistedCentralizerUnitsEquiv`. -/
theorem eq_smul_map_twistedCentralizerCoordinates_symm
    (hPi : SelfDualPiStatement.{0, v, max v uU, uU})
    (ψ : UnitaryAdditiveCharacter (BaseField p)) (δ : D.ExtensionPoints)
    (hnd : (twistedChartCentralizerTraceForm D h δ).Nondegenerate)
    {y₁ : GeneralLinear 1 (PadicField.rational p).Carrier}
    (Ψ : twistedCentralizer (MonoidHom.id _) y₁ ≃ₜ*
      twistedCentralizer (canonicalMultiplierTwist D) (canonicalExtensionCoordinates D h δ).2)
    (hΨ : ∀ t, ((Ψ t : CanonicalMultiplierGroup D) : GeneralLinear 1 L) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] L)
        (t : GeneralLinear 1 (PadicField.rational p).Carrier))
    (md : Measure (twistedCentralizer D.twist δ)) (l : ENNReal)
    [MeasurableSpace (twistedChartCentralizerAlgebra D h δ)]
    [BorelSpace (twistedChartCentralizerAlgebra D h δ)]
    [MeasurableSpace (twistedChartCentralizerAlgebra D h δ)ˣ]
    [BorelSpace (twistedChartCentralizerAlgebra D h δ)ˣ]
    [∀ w, MeasurableSpace (upperTwistedCommutant D h δ w)]
    [∀ w, BorelSpace (upperTwistedCommutant D h δ w)]
    [∀ w, MeasurableSpace (upperTwistedCommutant D h δ w)ˣ]
    [∀ w, BorelSpace (upperTwistedCommutant D h δ w)ˣ]
    [MeasurableSpace (multiplierTwistedAlgebra D h δ)]
    [BorelSpace (multiplierTwistedAlgebra D h δ)]
    [MeasurableSpace (multiplierTwistedAlgebra D h δ)ˣ]
    [BorelSpace (multiplierTwistedAlgebra D h δ)ˣ]
    (hd : md.map (twistedChartCentralizerEquiv D h δ) =
      l • unitHaarOfAdditive (twistedChartCentralizerAlgebra D h δ)
        (pairingSelfDualMeasure ψ (twistedChartCentralizerTraceForm D h δ))) :
    letI : ∀ w, IsTopologicalRing (upperTwistedCommutant D h δ w) := fun w =>
      inferInstanceAs (IsTopologicalRing (upperTwistedCommutant D h δ w).toSubring)
    letI : ∀ w, LocallyCompactSpace (upperTwistedCommutant D h δ w) := fun w =>
      have := isModuleTopology_upperTwistedCommutant D h δ w
      have := finiteDimensional_upperTwistedCommutant D h δ w
      have := baseField_locallyCompactSpace p
      (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperTwistedCommutant D h δ w)).1
    letI : IsTopologicalRing (multiplierTwistedAlgebra D h δ) :=
      inferInstanceAs (IsTopologicalRing (multiplierTwistedAlgebra D h δ).toSubring)
    letI : LocallyCompactSpace (multiplierTwistedAlgebra D h δ) :=
      have := isModuleTopology_multiplierTwistedAlgebra D h δ
      have := finiteDimensional_multiplierTwistedAlgebra D h δ
      have := baseField_locallyCompactSpace p
      (locallyCompact_t2_of_isModuleTopology (BaseField p) (multiplierTwistedAlgebra D h δ)).1
    md = l • ((Measure.pi fun w => (unitHaarOfAdditive (upperTwistedCommutant D h δ w)
        (pairingSelfDualMeasure ψ (upperTwistedTraceForm D h δ w))).map
          (upperTwistedCentralizerUnitsEquiv D h δ w).symm).prod
      ((unitHaarOfAdditive (multiplierTwistedAlgebra D h δ)
        (pairingSelfDualMeasure ψ (multiplierTwistedTraceForm D h δ))).map
          (multiplierTwistedCentralizerUnitsEquiv D h δ Ψ).symm)).map
            (twistedCentralizerCoordinates D h δ).symm := by
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  have := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  have hU := map_unitHaar_twistedChartCentralizerUnitsProdEquiv D h hPi ψ δ hnd
  have := isModuleTopology_upperTwistedCommutant D h δ
  have := isModuleTopology_multiplierTwistedAlgebra D h δ
  have := finiteDimensional_upperTwistedCommutant D h δ
  have := finiteDimensional_multiplierTwistedAlgebra D h δ
  have : ∀ w, IsTopologicalRing (upperTwistedCommutant D h δ w) := fun w =>
    inferInstanceAs (IsTopologicalRing (upperTwistedCommutant D h δ w).toSubring)
  have : ∀ w, IsTopologicalAddGroup (upperTwistedCommutant D h δ w) := fun w => inferInstance
  have : IsTopologicalRing (multiplierTwistedAlgebra D h δ) :=
    inferInstanceAs (IsTopologicalRing (multiplierTwistedAlgebra D h δ).toSubring)
  have := baseField_locallyCompactSpace p
  have : ∀ w, LocallyCompactSpace (upperTwistedCommutant D h δ w) := fun w =>
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperTwistedCommutant D h δ w)).1
  have : LocallyCompactSpace (multiplierTwistedAlgebra D h δ) :=
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (multiplierTwistedAlgebra D h δ)).1
  have : ∀ w, IsFiniteDimensionalOverLocalField (BaseField p) (upperTwistedCommutant D h δ w) :=
    fun w => ⟨inferInstance, inferInstance⟩
  have : IsFiniteDimensionalOverLocalField (BaseField p) (multiplierTwistedAlgebra D h δ) :=
    ⟨inferInstance, inferInstance⟩
  have : ∀ w, SecondCountableTopology (upperTwistedCommutant D h δ w) := fun w =>
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have : SecondCountableTopology (multiplierTwistedAlgebra D h δ) :=
    IsFiniteDimensionalOverLocalField.secondCountableTopology
  have hvalw := fun w => Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := upperTwistedCommutant D h δ w)
  have hvalm := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := BaseField p) (A := multiplierTwistedAlgebra D h δ)
  have : ∀ w, SecondCountableTopology (upperTwistedCommutant D h δ w)ˣ := fun w =>
    (hvalw w).isEmbedding.secondCountableTopology
  have : SecondCountableTopology (multiplierTwistedAlgebra D h δ)ˣ :=
    hvalm.isEmbedding.secondCountableTopology
  have : ∀ w, LocallyCompactSpace (upperTwistedCommutant D h δ w)ˣ := fun w =>
    (hvalw w).locallyCompactSpace
  have : LocallyCompactSpace (multiplierTwistedAlgebra D h δ)ˣ := hvalm.locallyCompactSpace
  have hsw := upperTwistedTraceForm_isSymm D h δ
  have hsm := multiplierTwistedTraceForm_isSymm D h δ
  obtain ⟨hndw, hndm⟩ := upperTwistedTraceForm_nondegenerate D h δ hnd
  have : ∀ w, (pairingSelfDualMeasure ψ (upperTwistedTraceForm D h δ w)).IsAddHaarMeasure :=
    fun w => isAddHaarMeasure_selfDualMeasure
      (isSelfDualBicharacter_pairingCharacter ψ (hsw w) (hndw w))
  have : (pairingSelfDualMeasure ψ (multiplierTwistedTraceForm D h δ)).IsAddHaarMeasure :=
    isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ hsm hndm)
  have : ∀ w, (unitHaarOfAdditive (upperTwistedCommutant D h δ w)
      (pairingSelfDualMeasure ψ (upperTwistedTraceForm D h δ w))).IsHaarMeasure := fun w =>
    isHaarMeasure_unitHaarOfAdditive (F := BaseField p) _
  have : (unitHaarOfAdditive (multiplierTwistedAlgebra D h δ)
      (pairingSelfDualMeasure ψ (multiplierTwistedTraceForm D h δ))).IsHaarMeasure :=
    isHaarMeasure_unitHaarOfAdditive (F := BaseField p) _
  have : ∀ w, SigmaFinite (unitHaarOfAdditive (upperTwistedCommutant D h δ w)
      (pairingSelfDualMeasure ψ (upperTwistedTraceForm D h δ w))) := fun w => inferInstance
  have : SigmaFinite (unitHaarOfAdditive (multiplierTwistedAlgebra D h δ)
      (pairingSelfDualMeasure ψ (multiplierTwistedTraceForm D h δ))) := inferInstance
  have : ∀ w, SecondCountableTopology (twistedCentralizer
        (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom
      ((canonicalExtensionCoordinates D h δ).1 w)) := fun w =>
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (CanonicalMultiplierGroup D) := inferInstance
  have : SecondCountableTopology (twistedCentralizer (canonicalMultiplierTwist D)
      (canonicalExtensionCoordinates D h δ).2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let Ξ := (twistedCentralizerCoordinates D h δ).toHomeomorph.toMeasurableEquiv
  let P := (twistedChartCentralizerUnitsProdHomeomorph D h δ).toMeasurableEquiv
  let φ := fun w => (upperTwistedCentralizerUnitsEquiv D h δ w).toHomeomorph.toMeasurableEquiv
  let φ₂ := (multiplierTwistedCentralizerUnitsEquiv D h δ Ψ).toHomeomorph.toMeasurableEquiv
  exact eq_smul_map_prod_of_map_eq Ξ (twistedChartCentralizerEquiv D h δ) P φ φ₂
    (twistedChartCentralizerUnitsProdEquiv_twistedChartCentralizerEquiv D h δ Ψ hΨ) md l _ _ _
    hd hU

/-- `ℚ_p` acts on the canonical copy of `K_w` through the completion map. -/
local instance splitPlaceFieldBaseAlgebraT (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Algebra (BaseField p) (splitPlaceField w).Carrier :=
  (FiniteExtension.completionMap (rationalPrimePlace p) w.1).toAlgebra

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Factor self-dual measures from the upper factors.** The pullbacks of the unit Haar
measures of the self-dual measures of the upper factor forms satisfy
`FactorSelfDualMeasures`, with the scalar `1`. -/
theorem factorSelfDualMeasures_upper (ψ : UnitaryAdditiveCharacter (BaseField p))
    (x : LocalPoints σ (rationalPrimePlace p)) (δ : D.ExtensionPoints) (w : UpperPlace E K p)
    (hndx : (upperCommutantTraceForm c h x w).Nondegenerate)
    (hndδ : (upperTwistedTraceForm D h δ w).Nondegenerate)
    [MeasurableSpace (upperCommutant c h x w)] [BorelSpace (upperCommutant c h x w)]
    [MeasurableSpace (upperCommutant c h x w)ˣ] [BorelSpace (upperCommutant c h x w)ˣ]
    [MeasurableSpace (upperTwistedCommutant D h δ w)]
    [BorelSpace (upperTwistedCommutant D h δ w)]
    [MeasurableSpace (upperTwistedCommutant D h δ w)ˣ]
    [BorelSpace (upperTwistedCommutant D h δ w)ˣ] :
    letI : IsTopologicalRing (upperCommutant c h x w) :=
      inferInstanceAs (IsTopologicalRing (upperCommutant c h x w).toSubring)
    letI : LocallyCompactSpace (upperCommutant c h x w) :=
      have := isModuleTopology_upperCommutant c h x w
      have := baseField_locallyCompactSpace p
      (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperCommutant c h x w)).1
    letI : IsTopologicalRing (upperTwistedCommutant D h δ w) :=
      inferInstanceAs (IsTopologicalRing (upperTwistedCommutant D h δ w).toSubring)
    letI : LocallyCompactSpace (upperTwistedCommutant D h δ w) :=
      have := isModuleTopology_upperTwistedCommutant D h δ w
      have := finiteDimensional_upperTwistedCommutant D h δ w
      have := baseField_locallyCompactSpace p
      (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperTwistedCommutant D h δ w)).1
    FactorSelfDualMeasures D ψ w.1 ((baseCoordinates c h x).1 w)
      ((canonicalExtensionCoordinates D h δ).1 w)
      ((unitHaarOfAdditive (upperCommutant c h x w)
        (pairingSelfDualMeasure ψ (upperCommutantTraceForm c h x w))).map
          (upperCentralizerUnitsEquiv c h x w).symm)
      ((unitHaarOfAdditive (upperTwistedCommutant D h δ w)
        (pairingSelfDualMeasure ψ (upperTwistedTraceForm D h δ w))).map
          (upperTwistedCentralizerUnitsEquiv D h δ w).symm) := by
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  have := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  have := baseField_locallyCompactSpace p
  let y := (baseCoordinates c h x).1 w
  let z := (canonicalExtensionCoordinates D h δ).1 w
  let : MeasurableSpace (factorCommutant w.1 y) := borel _
  have : BorelSpace (factorCommutant w.1 y) := ⟨rfl⟩
  let : MeasurableSpace (factorCommutant w.1 y)ˣ := borel _
  have : BorelSpace (factorCommutant w.1 y)ˣ := ⟨rfl⟩
  let : MeasurableSpace (factorTwistedCommutant D w.1 z) := borel _
  have : BorelSpace (factorTwistedCommutant D w.1 z) := ⟨rfl⟩
  let : MeasurableSpace (factorTwistedCommutant D w.1 z)ˣ := borel _
  have : BorelSpace (factorTwistedCommutant D w.1 z)ˣ := ⟨rfl⟩
  have := isModuleTopology_upperCommutant c h x w
  have : FiniteDimensional (BaseField p) (upperCommutant c h x w) :=
    FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (upperCommutant c h x w))
  have := isModuleTopology_upperTwistedCommutant D h δ w
  have := finiteDimensional_upperTwistedCommutant D h δ w
  have := isModuleTopology_factorCommutant (r := r) w.1 y
  have := finiteDimensional_factorCommutant (r := r) w.1 y
  have := isModuleTopology_factorTwistedCommutant D w.1 z
  have := finiteDimensional_factorTwistedCommutant D w.1 z
  have : IsTopologicalRing (upperCommutant c h x w) :=
    inferInstanceAs (IsTopologicalRing (upperCommutant c h x w).toSubring)
  have : IsTopologicalRing (upperTwistedCommutant D h δ w) :=
    inferInstanceAs (IsTopologicalRing (upperTwistedCommutant D h δ w).toSubring)
  have : IsTopologicalRing (factorCommutant w.1 y) :=
    IsModuleTopology.isTopologicalRing (BaseField p) _
  have : IsTopologicalRing (factorTwistedCommutant D w.1 z) :=
    IsModuleTopology.isTopologicalRing (BaseField p) _
  have : LocallyCompactSpace (upperCommutant c h x w) :=
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperCommutant c h x w)).1
  have : LocallyCompactSpace (upperTwistedCommutant D h δ w) :=
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (upperTwistedCommutant D h δ w)).1
  have : LocallyCompactSpace (factorCommutant w.1 y) :=
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (factorCommutant w.1 y)).1
  have : LocallyCompactSpace (factorTwistedCommutant D w.1 z) :=
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (factorTwistedCommutant D w.1 z)).1
  refine ⟨1, ?_, ?_⟩
  · rw [one_smul, Measure.map_map (continuous_factorCentralizerUnitsEquiv w.1 y).measurable
      (map_continuous (upperCentralizerUnitsEquiv c h x w).symm).measurable]
    have hfun : (factorCentralizerUnitsEquiv w.1 y ∘ (upperCentralizerUnitsEquiv c h x w).symm) =
        Units.map (factorUpperCommutantEquiv c h x w).symm.toRingEquiv.toMonoidHom := by
      funext u
      apply (Units.mapEquiv (factorUpperCommutantEquiv c h x w).toMulEquiv).injective
      change Units.mapEquiv (factorUpperCommutantEquiv c h x w).toMulEquiv
        (factorCentralizerUnitsEquiv w.1 y ((upperCentralizerUnitsEquiv c h x w).symm u)) = _
      exact (upperCentralizerUnitsEquiv c h x w).apply_symm_apply u |>.trans
        (Units.ext ((factorUpperCommutantEquiv c h x w).apply_symm_apply _).symm)
    rw [hfun]
    exact map_unitHaarOfAdditive_selfDual_of_algEquiv ψ _ _
      (upperCommutantTraceForm_isSymm c h x w) hndx (factorUpperCommutantEquiv c h x w).symm
      fun a b => by
        rw [← upperCommutantTraceForm_factorUpperCommutantEquiv, AlgEquiv.apply_symm_apply,
          AlgEquiv.apply_symm_apply]
  · rw [one_smul, Measure.map_map (continuous_factorTwistedCentralizerUnitsEquiv D w.1 z).measurable
      (map_continuous (upperTwistedCentralizerUnitsEquiv D h δ w).symm).measurable]
    have hfun : (factorTwistedCentralizerUnitsEquiv D w.1 z ∘
        (upperTwistedCentralizerUnitsEquiv D h δ w).symm) =
        Units.map (factorUpperTwistedCommutantEquiv D h δ w).symm.toRingEquiv.toMonoidHom := by
      funext u
      apply (Units.mapEquiv (factorUpperTwistedCommutantEquiv D h δ w).toMulEquiv).injective
      change Units.mapEquiv (factorUpperTwistedCommutantEquiv D h δ w).toMulEquiv
        (factorTwistedCentralizerUnitsEquiv D w.1 z
          ((upperTwistedCentralizerUnitsEquiv D h δ w).symm u)) = _
      exact (upperTwistedCentralizerUnitsEquiv D h δ w).apply_symm_apply u |>.trans
        (Units.ext ((factorUpperTwistedCommutantEquiv D h δ w).apply_symm_apply _).symm)
    rw [hfun]
    exact map_unitHaarOfAdditive_selfDual_of_algEquiv ψ _ _
      (upperTwistedTraceForm_isSymm D h δ w) hndδ (factorUpperTwistedCommutantEquiv D h δ w).symm
      fun a b => by
        rw [← upperTwistedTraceForm_factorUpperTwistedCommutantEquiv, AlgEquiv.apply_symm_apply,
          AlgEquiv.apply_symm_apply]

/-- The length of `C'_δ` over itself: the sum of the lengths of the twisted commutants of the
coordinates of `δ`, plus one for the multiplier. -/
theorem length_twistedChartCentralizerAlgebra (δ : D.ExtensionPoints) :
    Module.length (twistedChartCentralizerAlgebra D h δ) (twistedChartCentralizerAlgebra D h δ) =
      (∑ w : UpperPlace E K p, Module.length
        (factorTwistedCommutant D w.1 ((canonicalExtensionCoordinates D h δ).1 w))
        (factorTwistedCommutant D w.1 ((canonicalExtensionCoordinates D h δ).1 w))) + 1 := by
  rw [length_self_eq_of_ringEquiv (twistedChartCentralizerProdEquiv D h δ).toRingEquiv,
    length_self_pi_prod,
    ← length_self_eq_of_ringEquiv (multiplierTwistedFieldEquiv D h δ).toRingEquiv,
    length_self_field]
  congr 1

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The multiplier measures correspond under scalar extension.** The pullback of the unit
Haar measure of the self-dual measure on the multiplier part `L^φ` of `C'_δ` is the transport by
`Ψ` of the pullback of the unit Haar measure of the self-dual measure of `(s, t) ↦ s t` on
`ℚ_p`. -/
theorem map_multiplierTwistedCentralizerUnitsEquiv_symm (ψ : UnitaryAdditiveCharacter (BaseField p))
    (δ : D.ExtensionPoints) {y₁ : GeneralLinear 1 (PadicField.rational p).Carrier}
    (Ψ : twistedCentralizer (MonoidHom.id _) y₁ ≃ₜ*
      twistedCentralizer (canonicalMultiplierTwist D) (canonicalExtensionCoordinates D h δ).2)
    (hndm : (multiplierTwistedTraceForm D h δ).Nondegenerate)
    [MeasurableSpace (multiplierTwistedAlgebra D h δ)]
    [BorelSpace (multiplierTwistedAlgebra D h δ)]
    [MeasurableSpace (multiplierTwistedAlgebra D h δ)ˣ]
    [BorelSpace (multiplierTwistedAlgebra D h δ)ˣ]
    [MeasurableSpace (BaseField p)] [BorelSpace (BaseField p)]
    [MeasurableSpace (BaseField p)ˣ] [BorelSpace (BaseField p)ˣ] :
    letI : IsTopologicalRing (multiplierTwistedAlgebra D h δ) :=
      inferInstanceAs (IsTopologicalRing (multiplierTwistedAlgebra D h δ).toSubring)
    letI : LocallyCompactSpace (multiplierTwistedAlgebra D h δ) :=
      have := isModuleTopology_multiplierTwistedAlgebra D h δ
      have := finiteDimensional_multiplierTwistedAlgebra D h δ
      have := baseField_locallyCompactSpace p
      (locallyCompact_t2_of_isModuleTopology (BaseField p) (multiplierTwistedAlgebra D h δ)).1
    letI : LocallyCompactSpace (BaseField p) := baseField_locallyCompactSpace p
    (unitHaarOfAdditive (multiplierTwistedAlgebra D h δ)
        (pairingSelfDualMeasure ψ (multiplierTwistedTraceForm D h δ))).map
          (multiplierTwistedCentralizerUnitsEquiv D h δ Ψ).symm =
      ((unitHaarOfAdditive (BaseField p) (pairingSelfDualMeasure ψ (baseFieldMulForm p))).map
        (multiplierCentralizerUnitsEquiv y₁).symm).map Ψ := by
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  have := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  have := baseField_locallyCompactSpace p
  have := isModuleTopology_multiplierTwistedAlgebra D h δ
  have := finiteDimensional_multiplierTwistedAlgebra D h δ
  have : IsTopologicalRing (multiplierTwistedAlgebra D h δ) :=
    inferInstanceAs (IsTopologicalRing (multiplierTwistedAlgebra D h δ).toSubring)
  have : LocallyCompactSpace (multiplierTwistedAlgebra D h δ) :=
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (multiplierTwistedAlgebra D h δ)).1
  let κ := multiplierTwistedFieldEquiv D h δ
  have hκ : Continuous κ := IsModuleTopology.continuous_of_linearMap κ.toLinearMap
  have hκ' : Continuous κ.symm := IsModuleTopology.continuous_of_linearMap κ.symm.toLinearMap
  have hU : Continuous (Units.map κ.symm.toRingEquiv.toMonoidHom) :=
    (unitsHomeomorphOfRingEquiv κ.symm.toRingEquiv hκ' hκ).continuous
  have hfun : ⇑(multiplierTwistedCentralizerUnitsEquiv D h δ Ψ).symm =
      Ψ ∘ (multiplierCentralizerUnitsEquiv y₁).symm ∘
        Units.map κ.symm.toRingEquiv.toMonoidHom := rfl
  rw [hfun, ← Measure.map_map (map_continuous Ψ).measurable
      ((map_continuous (multiplierCentralizerUnitsEquiv y₁).symm).measurable.comp hU.measurable),
    ← Measure.map_map (map_continuous (multiplierCentralizerUnitsEquiv y₁).symm).measurable
      hU.measurable]
  congr 2
  exact map_unitHaarOfAdditive_selfDual_of_algEquiv ψ _ _
    (multiplierTwistedTraceForm_isSymm D h δ) hndm κ.symm fun a b => by
      have := multiplierTwistedTraceForm_multiplierTwistedFieldEquiv D h δ (κ.symm a) (κ.symm b)
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at this
      exact this.symm

end TwistedGlobal

end Langlands.Shimura.KottwitzLocal
