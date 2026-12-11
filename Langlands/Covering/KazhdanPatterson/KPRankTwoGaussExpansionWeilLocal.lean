import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionWeilTorus
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalIntegral

/-! # Principal units and the local integrals in the rank-two Weil cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.ClassFieldTheory.Local (discreteLocalValuation)
open GlobalClassFieldTheory.Reciprocity
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

local notation "H" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ

/-- At a tame finite place the pairing with a principal unit on the right is trivial. -/
theorem pairing_principalUnit_right {v : FinitePlace K}
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (a x : (placeCompletion K (.inl v))ˣ)
    (hx : 0 < FML.ord (placeCompletion K (.inl v)) ((x : placeCompletion K (.inl v)) - 1)) :
    H (.inl v) a x = 1 := by
  let F := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
  have h1 : ((x : placeCompletion K (.inl v)) - 1) <ᵥ 1 :=
    (FML.ord_lt_ord_iff (placeCompletion K (.inl v)) 1 _).mp (by rw [FML.ord_one]; exact hx)
  have hx' := (discreteLocalValuation F).vlt_one_iff.mp h1
  rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply]
  change KTheory.finitePlaceSteinbergSymbol v hζ x a = 1
  let ζv := KTheory.primitiveRoots_finitePlaceCompletion_nonempty hζ v
  rw [show KTheory.finitePlaceSteinbergSymbol v hζ x a =
      (KTheory.rootsOfUnityEquivOfRingHom (algebraMap K F) hζ).symm
        (KTheory.hilbertNormResidue ζv x a) from rfl,
    KTheory.hilbertNormResidue_tame (KTheory.natCast_residue_finitePlaceCompletion_ne_zero v hv)
      ζv x a,
    KTheory.tameSymbol_principalUnit_left (discreteLocalValuation F) x a hx',
    map_one, inv_one, map_one, map_one]

variable (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs

include hcoeff in
/-- At a tame finite place an element over the diagonal torus commutes with the lifts of the
principal units. -/
theorem commutator_principalUnit {v : FinitePlace K}
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {g : ((D).localCocycle (.inl v)).Extension} {t : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hg : projection _ g = diagonalMatrixUnits _ t) (b : (placeCompletion K (.inl v))ˣ)
    (hb : 0 < FML.ord (placeCompletion K (.inl v)) ((b : placeCompletion K (.inl v)) - 1)) :
    ⁅g, sectionMap ((D).localCocycle (.inl v)) (diagonalMatrixUnits _ ![b⁻¹, 1])⁆ = 1 := by
  rw [torus_commutator hζ hc ρ hJ s hs hcoeff (.inl v) hg rfl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one,
    map_inv, MonoidHom.inv_apply, div_inv_eq_mul, one_mul]
  rw [pairing_swap hζ (.inl v) (t 1) b, pairing_principalUnit_right hζ hv (t 1) b hb, inv_one,
    map_one]

include hcoeff in
/-- The commutator of an element over `diag(t₀, t₁)` with the lift of `diag(b⁻¹, 1)`. -/
theorem commutator_diag_unit (v : NumberFieldPlace K)
    {g : ((D).localCocycle v).Extension} {t : Fin 2 → (placeCompletion K v)ˣ}
    (hg : projection _ g = diagonalMatrixUnits _ t) (b : (placeCompletion K v)ˣ) :
    ⁅g, sectionMap ((D).localCocycle v) (diagonalMatrixUnits _ ![b⁻¹, 1])⁆ =
      inl _ (H v b (t 1)) := by
  rw [torus_commutator hζ hc ρ hJ s hs hcoeff v hg rfl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one,
    map_inv, MonoidHom.inv_apply, div_inv_eq_mul, one_mul]

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
