import Langlands.Covering.KazhdanPatterson.KPAdelicCorootDefect
import Langlands.Covering.KazhdanPatterson.KPNumberFieldInfiniteTopologies
import Langlands.Covering.KazhdanPatterson.KPRealAngleCovariance

/-! # The central action of a full turn at a real place -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField KTheory Langlands.KTheory Langlands.Global
open Langlands.Archimedean Langlands.GeneralLinear Langlands.NormalizedIntertwining.Archimedean
open RealBlockRotation
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical Real

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  (hζ : (primitiveRoots 2 K).Nonempty) {v : NumberField.InfinitePlace K} (hv : v.IsReal)

private theorem realPlaceUnitIdele_neg_one :
    (ArchimedeanPlaceModel.ofIsReal hv).unitIdele.toMonoidHom (-1) =
      IdeleGroup.equivAdeleRingUnits (singlePlaceIdele (.inr v) (-1)) := by
  have hmap : Units.map (realPlaceRingEquiv hv).symm.toMonoidHom (-1) = -1 :=
    Units.map_neg_one (realPlaceRingEquiv hv).symm
  change infiniteIdeleInclusion K v (Units.map (realPlaceRingEquiv hv).symm.toMonoidHom (-1)) = _
  rw [hmap]
  apply Units.ext
  apply Prod.ext
  · funext w
    change (Pi.mulSingle v (-1 : InfiniteCompletion K v)) w =
      (IdeleGroup.infiniteComponent w (IdeleGroup.infinitePlaceIdele v (-1))).val
    by_cases hw : w = v
    · subst w
      rw [Pi.mulSingle_eq_same, IdeleGroup.infinitePlaceIdele_infiniteComponent_same]
      rfl
    · rw [Pi.mulSingle_eq_of_ne hw, IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne _ _ _ hw]
      rfl
  · change (1 : FiniteAdeles K) = (IdeleGroup.finiteEquivFiniteAdeleUnits (K := K) 1).val
    rw [map_one]
    rfl

private theorem ideleHilbertPairing_realPlace_neg_one :
    ideleHilbertPairing hζ (singlePlaceIdele (.inr v) (-1)) (singlePlaceIdele (.inr v) (-1)) =
      (realPlaceRootsEquiv hζ hv).symm realQuadraticNegOne := by
  rw [ideleHilbertPairing_apply, finprod_eq_single _ (.inr v)]
  · simp only [ideleHilbertFactor, idelePlaceComponent_singlePlaceIdele_same]
    apply (realPlaceRootsEquiv hζ hv).injective
    have hmap : Units.map (realPlaceRingEquiv hv).toMonoidHom (-1) = -1 :=
      Units.map_neg_one (realPlaceRingEquiv hv)
    rw [realPlaceRootsEquiv_placeSteinbergSymbol, MulEquiv.apply_symm_apply, hmap,
      realQuadraticHilbertSymbol_apply]
    norm_num
  · intro w hw
    change placeHilbertPairing hζ w
      (idelePlaceComponent w (singlePlaceIdele (.inr v) (-1)))
      (idelePlaceComponent w (singlePlaceIdele (.inr v) (-1))) = 1
    rw [idelePlaceComponent_singlePlaceIdele_of_ne hw, map_one]

private theorem adelicProjection_corootLift_realPlace_neg_one
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) 2) r) (rootsOfUnity 2 K))
    {i j : Fin r} (hij : j.val = i.val + 1) (hne : i ≠ j) :
    kpNumberFieldAdelicProjection D (kpAdelicCorootLift D hne
        (IdeleGroup.equivAdeleRingUnits (singlePlaceIdele (.inr v) (-1)))) =
      (ArchimedeanPlaceModel.ofIsReal hv).inclusion r (blockRotation r i π) := by
  rw [kpAdelicCorootLift_projects, ← realPlaceUnitIdele_neg_one hv]
  have hp : (i : ℕ) + 1 < r := hij ▸ j.isLt
  have hi : RealBlockRotation.ia hp = i := Fin.ext rfl
  have hj : RealBlockRotation.ib hp = j := Fin.ext hij.symm
  have hrot : blockRotation r i π = Iwasawa.diagonalUnits (adjacentDiagonal ℝ i j (-1) (-1)) := by
    rw [blockRotation_pi hp, hi, hj]
    apply Units.ext
    rw [Units.val_mul, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply,
      signReflection_val, signReflection_val, Matrix.diagonal_mul_diagonal,
      Iwasawa.diagonalUnits_val]
    congr 1
    funext a
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      simp [adjacentDiagonal, hai, haj, hne, hne.symm]
  rw [hrot, (ArchimedeanPlaceModel.ofIsReal hv).inclusion_diagonalUnits]
  congr 1
  funext a
  have hinv :
      ((ArchimedeanPlaceModel.ofIsReal hv).unitIdele (-1))⁻¹ =
        (ArchimedeanPlaceModel.ofIsReal hv).unitIdele (-1) := by
    rw [← map_inv]
    simp
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    simp [kpAdelicCorootCoordinates, adjacentDiagonal, hai, haj, hne.symm, hinv]

variable (c : ℤ) (hc : ∀ w : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K w)))
  (ρ : ∀ w : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K w)).ker →* rootsOfUnity 2 K)
  {J : ∀ w : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) 2,
    J w = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)

local notation "D" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "p" => kpNumberFieldAdelicProjection D
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "ε₂" => MulEquiv.symm (realPlaceRootsEquiv hζ hv) realQuadraticNegOne

/-- An adjacent real rotation homomorphism in the quadratic Hilbert-symbol cover
sends a full turn to the central coefficient corresponding to `-1`. -/
def KPRealRotationMonodromyStatement : Prop :=
  (∀ w : NumberFieldPlace K, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K w)ˣ),
    ρ w (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ w a b)⁻¹) →
  ∀ {i j : Fin r}, j.val = i.val + 1 →
    ∀ k : ℝ → (D).cocycle.Extension,
      (∀ s t, k (s + t) = k s * k t) →
      p (k π) = (P).inclusion r (blockRotation r i π) →
      k (2 * π) = inl (D).cocycle ε₂

theorem kpRealRotationMonodromy : KPRealRotationMonodromyStatement hζ hv c hc ρ hJ s hs := by
  intro hcoeff i j hij k hk hproj
  have hne : i ≠ j := by omega
  let a := singlePlaceIdele (Sum.inr v) (-1)
  let L (b : IdeleGroup K) := kpAdelicCorootLift D hne (IdeleGroup.equivAdeleRingUnits b)
  have hL : p (L a) = (P).inclusion r (blockRotation r i π) :=
    adelicProjection_corootLift_realPlace_neg_one hv D hij hne
  have hpow : k π ^ 2 = L a ^ 2 :=
    Langlands.pow_eq_of_map_eq_of_central_kernel 2 p (kpNumberFieldAdelicProjection_ker_le_center D)
      (kpNumberFieldAdelicProjection_ker_pow D (fun b => Subtype.ext b.property)) (hproj.trans hL.symm)
  have hmul (x y : IdeleGroup K) :
      L x * L y = inl (D).cocycle (ideleHilbertPairing hζ x y) * L (x * y) :=
    kpAdelicCorootLift_mul hζ c hc ρ hJ s hs hcoeff hne x y
  have hL₁ : L 1 = 1 := by
    apply mul_right_cancel (b := L 1)
    simpa only [one_mul, map_one, MonoidHom.one_apply] using hmul 1 1
  have haa : a * a = 1 := by
    dsimp only [a]
    rw [← map_mul]
    simp
  rw [two_mul, hk, ← pow_two, hpow, pow_two, hmul, haa, hL₁, mul_one]
  exact congrArg (inl (D).cocycle) (ideleHilbertPairing_realPlace_neg_one hζ hv)

omit [NumberField K] in
/-- A genuine coefficient character sends the real full-turn coefficient to `-1`. -/
theorem realRotationMonodromy_coefficient (ε : rootsOfUnity 2 K →* ℂˣ) (hε : Function.Injective ε) :
    (ε ε₂ : ℂ) = -1 := by
  have hne : ε₂ ≠ 1 := by
    intro h
    have he := congrArg (realPlaceRootsEquiv hζ hv) h
    rw [MulEquiv.apply_symm_apply, map_one] at he
    have := congrArg (fun z : rootsOfUnity 2 ℝ => ((z : ℝˣ) : ℝ)) he
    norm_num at this
  have hs : (ε ε₂ : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, show ε₂ ^ 2 = 1 from Subtype.ext (ε₂).property,
      map_one]
    rfl
  have hz : ((ε ε₂ : ℂ) - 1) * ((ε ε₂ : ℂ) + 1) = 0 := by
    linear_combination hs
  rcases mul_eq_zero.mp hz with h | h
  · have he : ε ε₂ = ε 1 := by
      apply Units.ext
      simpa only [map_one, Units.val_one] using sub_eq_zero.mp h
    exact (hne (hε he)).elim
  · exact eq_neg_of_add_eq_zero_left h

end Langlands.KazhdanPatterson.WeilHilbertSymbol
