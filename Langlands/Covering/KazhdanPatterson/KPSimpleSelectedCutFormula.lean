import Langlands.Covering.KazhdanPatterson.KPSelectedCutCoroot

/-! # The simple intertwining integrand on a selected rectangle -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter KTheory Set Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.Global.IdeleAbsoluteValue (full full_pos)
open NormalizedTwoCocycle.Extension (projection)
open WeilHilbertSymbol (kpSimpleCorootWeight kpSimpleCorootWeight_apply)
open scoped Classical NNReal

attribute [local instance] trivialCoefficientAction

universe u

variable {K A : Type u} [Field K] [NumberField K] [CommGroup A] {n r : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "e" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)
local notation "W" => kpSimpleCorootWeight (K := K) (n := n)

variable {i j : Fin r} (hne : i ≠ j) (S : Finset (FinitePlace K))

local notation "I" => KPSelectedProductIndex S
local notation "F" => KPSelectedProductCompletion S
local notation "P" => kpSelectedCoverPlaces S

/-- The value in the inverse-coordinate chart with its fixed coroot representative.
The inverse weight removes the norm factor of that representative. -/
def kpSimpleSelectedCutCoefficient (a : ∀ k : I, Option (F k)ˣ)
    (z : ℂ) (f : E → ℂ) (g : E) (x : ∀ k : I, F k) : ℂ :=
  let b := e (kpSelectedPlaceIdele S (kpSelectedRectangleRepresentativeUnits S a) : _root_.IdeleGroup K)
  let R := kpSimpleSelectedBruhatRemainder D hne P (kpSelectedRectangleTailPlaces S a)
    (kpSelectedProductToCover S x)
  ((W z b)⁻¹ : ℂˣ) * f (kpAdelicCorootLift D hne b * (R * g))

theorem kpSimpleSelectedCutCoefficient_zero (a : ∀ k : I, Option (F k)ˣ)
    (ha : ∀ k, (a k).isSome) (z : ℂ) (f : E → ℂ) (g : E) :
    let b := e (kpSelectedPlaceIdele S (kpSelectedRectangleRepresentativeUnits S a) : _root_.IdeleGroup K)
    kpSimpleSelectedCutCoefficient D hne S a z f g 0 =
      ((W z b)⁻¹ : ℂˣ) * f (kpAdelicCorootLift D hne b * g) := by
  simp only [kpSimpleSelectedCutCoefficient, kpSelectedRectangleTailPlaces_eq S a ha,
    kpSelectedProductToCover_zero, kpSimpleSelectedBruhatRemainder_zero, one_mul]

section Continuity

variable [∀ v : KTheory.NumberFieldPlace K, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v : KTheory.NumberFieldPlace K, IsTopologicalGroup (D.localCocycle v).Extension]

theorem continuous_kpSimpleSelectedCutCoefficient
    (hA : ∀ a : A, a ^ n = 1)
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (a : ∀ k : I, Option (F k)ˣ) (G : ℂ → E → ℂ) (g : E)
    (hG : letI := D.adelicTopology; Continuous (Function.uncurry G)) :
    Continuous (fun q : ℂ × (∀ k : I, F k) =>
      kpSimpleSelectedCutCoefficient D hne S a q.1 (G q.1) g q.2) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let b := e (kpSelectedPlaceIdele S (kpSelectedRectangleRepresentativeUnits S a) : _root_.IdeleGroup K)
  let R := kpSimpleSelectedBruhatRemainder D hne P (kpSelectedRectangleTailPlaces S a)
  have hR : Continuous (fun x => R (kpSelectedProductToCover S x)) :=
    (continuous_kpSimpleSelectedBruhatRemainder D hA hOpen hπ hne P
      (kpSelectedRectangleTailPlaces S a)).comp (continuous_kpSelectedProductToCover S)
  have hW : Continuous (fun z : ℂ => (((W z b)⁻¹ : ℂˣ) : ℂ)) := by
    simp_rw [← map_inv, kpSimpleCorootWeight_apply]
    have hpos := full_pos K b⁻¹
    exact (continuous_const_cpow' (Complex.ofReal_ne_zero.mpr hpos.ne')).comp
      (continuous_const.add (continuous_id.div_const (n : ℂ)))
  exact (hW.comp continuous_fst).mul (hG.comp
    (continuous_fst.prodMk (continuous_const.mul ((hR.comp continuous_snd).mul continuous_const))))

end Continuity

/-- In the empty-tail chart the simple integrand is the value of the section on
the signed Weyl remainder. On a cut rectangle it is the fixed representative
coefficient times the scalar weight of the actual inverse-coordinate idèle. -/
def KPSimpleSelectedCutFormulaStatement [TopologicalSpace E]
    {σ : RationalGL K r →* E} : Prop :=
  ∀ (U : UnipotentLiftFamily p σ), (∀ γ, p (σ γ) = AdelicGL.rational K r γ) →
    (∀ a : A, a ^ n = 1) → i.val + 1 = j.val →
    (∀ v ∉ P, v ∈ kpNumberFieldTamePlaces n) →
    ∀ (z : ℂ) (f : E → ℂ) (g : E),
    (∀ (b : Fin r → Kˣ) (y : E), f (σ (diagonalMatrixUnits K b) * y) = f y) →
    (∀ (X : Matrix (Fin r) (Fin r) (Adeles K)) (y : E), f (borelUnipotentLift U X * y) = f y) →
    (∀ (y k : E), k ∈ D.liftedLevelAway (P : Set V) → f (y * k * g) = f (y * g)) →
    (∀ (a b : _root_.IdeleGroup K) (y : E),
      ((W z (e (b ^ n * a)))⁻¹ : ℂˣ) * f (kpAdelicCorootLift D hne (e (b ^ n * a)) * y) =
        ((W z (e a))⁻¹ : ℂˣ) * f (kpAdelicCorootLift D hne (e a) * y)) →
    ∀ (a : ∀ k : I, Option (F k)ˣ) (x : ∀ k : I, F k),
    x ∈ kpSelectedCutRectangle S n a →
    let b := e (kpSelectedPlaceIdele S (kpSelectedRectangleInverseUnits S a x) : _root_.IdeleGroup K)
    f (kpSimpleSelectedBruhatRemainder D hne P ∅ (kpSelectedProductToCover S x) * g) =
      (W z b : ℂ) * kpSimpleSelectedCutCoefficient D hne S a z f g
        (kpSelectedRectangleCoordinate S a x)

theorem kpSimpleSelectedCutFormula [TopologicalSpace E] {σ : RationalGL K r →* E} :
    KPSimpleSelectedCutFormulaStatement D hne S (σ := σ) := by
  intro U hσ hA hij hS z f g hfdiag hfupper hfright hcov a x hx b
  let ι := ↥(permutationInversions r (Equiv.swap i j)⁻¹)
  let Y : ι → Adeles K := fun _ => kpSelectedProductAdele S x
  let T := kpSelectedRectangleTailPlaces S a
  have hint : ∀ v ∉ P, kpAdeleEval v (kpSelectedProductAdele S x) ∈ O v := by
    intro v hv
    rw [kpAdeleEval_kpSelectedProductAdele_notMem S x hv]
    exact (O v).zero_mem
  have hEmpty := borelIntertwiningIntegrand_eq_selectedBruhat D U hσ hA hij P hS ∅
    (Set.empty_subset _) f g hfdiag hfupper hfright Y 1 hint (by simp) (fun v _ => by simp)
  have hcoroot : kpAdelicCorootLift D hne (1 : Ideles K) = 1 := by
    simpa only [inv_mul_cancel, inv_one] using
      (kpAdelicWeylRootLift_inv_mul D hA hne (1 : Ideles K)).symm
  have hcoords : kpSimpleSelectedBruhatCoordinates P ∅ (kpSelectedProductAdele S x) =
      kpSelectedProductToCover S x := by
    funext v
    simp only [kpSimpleSelectedBruhatCoordinates, Set.mem_empty_iff_false, ite_false,
      kpAdeleEval_kpSelectedProductAdele_mem]
  dsimp only [Y] at hEmpty
  rw [hcoroot, one_mul, hcoords] at hEmpty
  have hEval := kpSelectedCutCoordinates S n a x hx
  have hTail := borelIntertwiningIntegrand_eq_selectedBruhat D U hσ hA hij P hS T
    (kpSelectedRectangleTailPlaces_subset S a) f g hfdiag hfupper hfright Y b hint hEval.1 hEval.2
  dsimp only [Y] at hTail
  rw [kpSimpleSelectedBruhatCoordinates_cut S a x, mul_assoc] at hTail
  let B := kpSelectedPlaceIdele S (kpSelectedRectangleRepresentativeUnits S a)
  let y := kpSimpleSelectedBruhatRemainder D hne P T
    (kpSelectedProductToCover S (kpSelectedRectangleCoordinate S a x)) * g
  obtain ⟨d, hd⟩ := kpSelectedRectangleIdele_eq_pow_mul S hx
  have h := hcov B d y
  rw [← hd] at h
  change ((W z b)⁻¹ : ℂˣ) * f (kpAdelicCorootLift D hne b * y) =
    kpSimpleSelectedCutCoefficient D hne S a z f g (kpSelectedRectangleCoordinate S a x) at h
  rw [← hEmpty, hTail, ← h, ← mul_assoc ((W z b : ℂˣ) : ℂ),
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

end Langlands.KazhdanPatterson
