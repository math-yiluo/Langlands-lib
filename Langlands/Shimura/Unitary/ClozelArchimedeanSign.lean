import Langlands.Shimura.Unitary.ClozelSimilitudeTensorRealization
import Langlands.Shimura.Unitary.ClozelCoefficientParity
import Langlands.Shimura.Unitary.SimilitudeAutomorphicArchimedeanUnitarity

/-! # The real scalar sign on the selected similitude summand -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraInvolution KottwitzReal Langlands.Archimedean
open Langlands.Global Langlands.GroupScheme RestrictionSplitCentre AdelicGroupPoints

section MatrixSign

variable (n : ℕ) (I : Type) [DecidableEq I] (d : I)

local notation "M" => I → Matrix (Fin n) (Fin n) ℂ
local notation "J" => harrisArchimedeanInvolution n I d

/-- The scalar matrix `-1` in the unitary compact of the Harris pair. -/
def harrisUnitaryScalarSign : harrisUnitaryK n I d := by
  let x : (J).unitary := ⟨(-1 : Mˣ), by
    rw [AlgebraInvolution.mem_unitary_iff]
    change (-1 : M) * (J) (-1) = 1
    simp only [map_neg, AlgebraInvolution.map_one, neg_mul_neg, one_mul]⟩
  refine ⟨x, ?_⟩
  change (-1 : Matrix (Fin n) (Fin n) ℂ) * signatureMatrix n (n - 1) =
    signatureMatrix n (n - 1) * (-1)
  simp

theorem harrisUnitaryScalarSign_inclusion :
    (harrisUnitaryKInclusion n I d (harrisUnitaryScalarSign n I d)).val =
      (J).scalarSimilitude (-1 : ℝˣ) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (-1 : M) = algebraMap ℝ M (-1)
    rw [map_neg, _root_.map_one]
  · change (1 : ℝˣ) = (-1 : ℝˣ) ^ 2
    simp

theorem harrisUnitaryScalarSign_ad (X : HarrisUnitaryLieAlgebra n I) :
    (harrisUnitaryPair n I d).ad (harrisUnitaryScalarSign n I d) X = X := by
  change harrisUnitaryAd n I d (harrisUnitaryScalarSign n I d).val X = X
  rw [harrisUnitaryAd_apply]
  change (-1 : HarrisUnitaryLieAlgebra n I) * X * (-1) = X
  simp

end MatrixSign

namespace CentralSimpleUnitaryData

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "S₀" => (Gm (Spec R)).toGrp
local notation "S" => SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G S
local notation "Bi" => CommAlgCat.of ℚ (InfiniteAdeles ℚ)
local notation "Bf" => CommAlgCat.of ℚ (FiniteAdeles ℚ)
local notation "σ" => D.rationalInvolution

set_option maxHeartbeats 1050000 in
/-- The actual scalar adelic point of a real idele goes to the corresponding
real scalar similitude with trivial finite component. -/
theorem adelicPointsContinuousEquiv_clozelRealScalar (t : ℝˣ) :
    D.adelicPointsContinuousEquiv (scalar
      (clozelScalarAdelicEquiv.symm (RationalIdeleSign.realInclusion t))) =
      (((σ).baseChange ℝ).scalarSimilitude t, 1) := by
  let a := RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv
  let t' := Units.map a.toAlgEquiv.toMonoidHom t
  let s := (Gm.affineUnitsEquiv R Bi).symm t'
  let x := ofInfinite ℚ S₀ s
  have hx : clozelScalarAdelicEquiv x = RationalIdeleSign.realInclusion t := by
    let f := CommAlgCat.ofHom (AlgHom.fst ℚ (InfiniteAdeles ℚ) (FiniteAdeles ℚ))
    let h := CommAlgCat.ofHom (AlgHom.snd ℚ (InfiniteAdeles ℚ) (FiniteAdeles ℚ))
    have hf : (ideleProductEquiv ℚ (clozelScalarAdelicEquiv x)).1 =
        Gm.affineUnitsEquiv R Bi (infinite ℚ S₀ x) :=
      (Gm.affineUnitsEquiv_naturality R f x).symm
    have hh : (ideleProductEquiv ℚ (clozelScalarAdelicEquiv x)).2 =
        Gm.affineUnitsEquiv R Bf (AdelicGroupPoints.finite ℚ S₀ x) :=
      (Gm.affineUnitsEquiv_naturality R h x).symm
    apply (ideleProductEquiv ℚ).injective
    change _ = ideleProductEquiv ℚ ((ideleProductEquiv ℚ).symm (t', 1))
    rw [ContinuousMulEquiv.apply_symm_apply]
    apply Prod.ext
    · rw [hf]
      change Gm.affineUnitsEquiv R Bi (infinite ℚ S₀ (ofInfinite ℚ S₀ s)) = t'
      rw [infinite_ofInfinite, MulEquiv.apply_symm_apply]
    · rw [hh]
      change Gm.affineUnitsEquiv R Bf (AdelicGroupPoints.finite ℚ S₀ (ofInfinite ℚ S₀ s)) = 1
      rw [finite_ofInfinite, _root_.map_one]
  rw [← hx, ContinuousMulEquiv.symm_apply_apply]
  change D.adelicPointsContinuousEquiv (scalar (ofInfinite ℚ S₀ s)) = _
  rw [map_ofInfinite, D.adelicPointsContinuousEquiv_ofInfinite]
  apply Prod.ext
  · change (σ).pointsMap a.toAlgEquiv.symm.toAlgHom
      (SchemeModel.affinePointsEquiv D.rationalBasis σ Bi (s ≫ (S).hom.hom)) = _
    rw [SchemeModel.affinePointsEquiv_scalarTorus, MulEquiv.apply_symm_apply,
      pointsMap_scalarSimilitude]
    congr 1
    apply Units.ext
    exact a.symm_apply_apply t.val
  · rfl

set_option maxHeartbeats 850000 in
theorem clozelUnitaryScalarCharacterOnPoints_realSign (e : ℕ) (χ : HeckeCharacter ℚ)
    (hχ : ∀ t : ℝˣ, χ.onIdeles (RationalIdeleSign.realInclusion t) =
      RationalIdeleSign.complexOfRealUnit t ^ e) :
    (clozelUnitaryScalarCharacterOnPoints χ
      (clozelScalarAdelicEquiv.symm (RationalIdeleSign.realInclusion (-1))) : ℂ) = (-1) ^ e := by
  let s := clozelScalarAdelicEquiv.symm (RationalIdeleSign.realInclusion (-1))
  have hs : (clozelScalarHeckeCharacterOnPoints χ s : ℂ) = (-1) ^ e := by
    change (χ.onIdeles (clozelScalarAdelicEquiv (clozelScalarAdelicEquiv.symm _)) : ℂ) = _
    rw [ContinuousMulEquiv.apply_symm_apply, hχ, Units.val_pow_eq_pow_val]
    change (((-1 : ℝ) : ℂ)) ^ e = (-1 : ℂ) ^ e
    simp
  have hn : ‖(clozelScalarHeckeCharacterOnPoints χ s : ℂ)‖ = 1 := by rw [hs, norm_pow]; simp
  rw [clozelUnitaryScalarCharacterOnPoints_eq_of_norm_one χ s hn]
  exact hs

variable [IsScalarTower E F A] [Module.Finite ℚ A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

local notation "I" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "ι" => D.unitaryArchimedeanPairInclusion C
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "sgn" => harrisUnitaryScalarSign (r + 1) I d₀

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
set_option maxHeartbeats 1300000 in
private theorem unitaryArchimedeanPairInclusion_sign :
    ((ι).groupHom sgn).val = ((σ).baseChange ℝ).scalarSimilitude (-1 : ℝˣ) := by
  let k := (ι).groupHom sgn
  have hk : κ k = harrisUnitaryKInclusion (r + 1) I d₀ sgn := by
    change κ ((κ).symm _) = _
    rw [MulEquiv.apply_symm_apply]
  apply (D.realChartHomeomorph C).injective
  change (κ k).val = D.realChartHomeomorph C (((σ).baseChange ℝ).scalarSimilitude (-1 : ℝˣ))
  rw [hk, harrisUnitaryScalarSign_inclusion]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact ((D.realMatrixEquiv C).commutes (-1 : ℝ)).symm
  · rfl

variable {hG : IsConnectedReductive D.rationalGroupScheme}
  {hU : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme
    centralSplitTorusCharacter hU)}

set_option maxHeartbeats 2100000 in
/-- The unitary compact scalar sign acts on the selected archimedean factor
by the parity of the rational scalar exponent. -/
theorem ClozelSimilitudeTensorRealization.archimedeanSign
    (Q : D.ClozelSimilitudeTensorRealization C hG hU T₀) (v : Q.factors.archimedean) :
    Q.factors.compactAction ((ι).groupHom sgn) v = (-1 : ℂ) ^ Q.exponent • v := by
  let F₀ := Q.factors
  let J₀ := Q.joint
  obtain ⟨y, hy⟩ : ∃ y : F₀.finite, y ≠ 0 := by
    by_contra! h
    apply Q.finiteIntertwiner_ne_zero
    ext y
    simp [h y]
  let W := Q.subspace ⊓ canonicalL2FiniteSubmodule hG Q.adelicCompact
  let b := F₀.archimedeanHilbertSlice y
  have hb : Function.Injective b := by
    let e := TensorProduct.comm ℂ F₀.finite F₀.archimedean
    let B := W.subtype ∘ₗ F₀.realization.toLinearMap ∘ₗ e.toLinearMap
    exact Langlands.Automorphic.PlaceComponent.tensorSlice_injective
      (Ξ := B) (W.subtype_injective.comp (F₀.realization.injective.comp e.injective)) hy
  let w := F₀.realization (v ⊗ₜ[ℂ] y)
  let k := (ι).groupHom sgn
  have hk₁ : k.val = ((σ).baseChange ℝ).scalarSimilitude (-1 : ℝˣ) :=
    unitaryArchimedeanPairInclusion_sign D C
  have hk : k.val ∈ D.archimedeanCompact C := by
    refine (D.mem_archimedeanCompact_iff C k.val).mpr ⟨k.property, ?_⟩
    rw [hk₁]
    change (-1 : ℝˣ) ^ 2 = 1
    simp
  let s := clozelScalarAdelicEquiv.symm (RationalIdeleSign.realInclusion (-1))
  let g := ofInfinite ℚ G (D.infiniteAdelicPointsContinuousEquiv.symm k.val)
  have hg : scalar s = g := by
    apply D.adelicPointsContinuousEquiv.injective
    rw [D.adelicPointsContinuousEquiv_clozelRealScalar, D.adelicPointsContinuousEquiv_ofInfinite,
      ContinuousMulEquiv.apply_symm_apply, hk₁]
  have hs := (D.mem_clozelScalarL2 hG _ w.val).mp (Q.scalarCharacter w.property.1) s
  rw [hg] at hs
  change canonicalL2BoundedRightAction hG g w.val =
    (clozelUnitaryScalarCharacterOnPoints Q.character s : ℂ) • w.val at hs
  rw [clozelUnitaryScalarCharacterOnPoints_realSign Q.exponent Q.character Q.character_infinity] at hs
  obtain ⟨u, hu, hforms⟩ := J₀.compactTransport k.val hk w
  have hu' : F₀.realization ((F₀.compactAction k v) ⊗ₜ[ℂ] y) = u := J₀.injective (by
    have hinter := F₀.intertwinesCompact k (v ⊗ₜ[ℂ] y)
    simp only [LinearMap.rTensor_tmul] at hinter
    exact hinter.trans hforms.symm)
  change F₀.compactAction k v = _
  apply hb
  rw [map_smul]
  change (F₀.realization ((F₀.compactAction k v) ⊗ₜ[ℂ] y)).val = (-1 : ℂ) ^ Q.exponent • w.val
  rw [hu', hu]
  exact hs

set_option maxHeartbeats 1200000 in
/-- Nonzero unitary cohomology makes the scalar exponent of the original
coefficient system congruent to that of the selected similitude summand
modulo two. -/
theorem ClozelSimilitudeTensorRealization.even_of_tensorCohomology
    (Q : D.ClozelSimilitudeTensorRealization C hG hU T₀)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (HarrisRealGroup (r + 1) I d₀) V)
    (ξ : HarrisUnitaryLieAlgebra (r + 1) I →ₗ⁅ℂ⁆ Module.End ℂ V) (w : ℤ)
    (hw : ∀ t : ℝˣ, τ ((harrisArchimedeanInvolution (r + 1) I d₀).scalarSimilitude t) =
      ((t : ℝ) : ℂ) ^ w • LinearMap.id)
    (q : ℕ) (h : Nontrivial (harrisUnitaryTensorCohomology
      (Q.factors.compactAction.comp (ι).groupHom) (Q.factors.lieAction.comp (ι).lieHom)
      (τ.comp (harrisArchimedeanInvolution (r + 1) I d₀).unitaryInclusion) ξ q)) :
    Even ((Q.exponent : ℤ) + w) := by
  let τK := (τ.comp (harrisArchimedeanInvolution (r + 1) I d₀).unitaryInclusion).comp
    (harrisUnitaryK (r + 1) I d₀).subtype
  have hσ (v : V) : τK sgn v = ((-1 : ℂ) ^ w) • v := by
    change τ (harrisUnitaryKInclusion (r + 1) I d₀ sgn).val v = _
    rw [harrisUnitaryScalarSign_inclusion, hw]
    change (((-1 : ℝ) : ℂ) ^ w) • v = _
    simp
  exact even_clozelCoefficientWeight_of_tensorCohomology (harrisUnitaryPair (r + 1) I d₀)
    _ _ τK ξ q Q.exponent w sgn (harrisUnitaryScalarSign_ad (r + 1) I d₀)
    (Q.archimedeanSign D C) hσ h

end CentralSimpleUnitaryData

end Langlands.Shimura
