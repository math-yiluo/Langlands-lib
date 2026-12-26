import Langlands.Endoscopy.SimultaneousTransfer.Bifactor
import Langlands.Endoscopy.SimultaneousTransfer.InversionWeil
import Mathlib.FieldTheory.Galois.Infinite

/-! # The split multiplicative pairing and the inversion bifacteur -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Inversion
open Principal LocalClassField Weil.Local

namespace SplitPairing
variable (K : Type) [Field K]

/-- The natural action of the absolute Galois group on geometric units. -/
def action : GaloisSide K →* MulAut (AlgebraicClosure K)ˣ where
  toFun σ := Units.mapEquiv σ.toMulEquiv
  map_one' := by ext; rfl
  map_mul' σ τ := by ext; rfl

/-- The complex `[1 → Gₘ]` on geometric points. -/
def points := TorusComplex.points (action K)

/-- Rational units as geometric points. -/
def bar : Kˣ →* (AlgebraicClosure K)ˣ :=
  Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom

variable {K}

theorem bar_cycle (u : Kˣ) : (points K).IsCycle (1, bar K u) := by
  refine ⟨IsLocallyConstant.const _, fun _ _ => Subsingleton.elim _ _, fun σ => ?_⟩
  have h : action K σ (bar K u) = bar K u := Units.ext (σ.commutes (u : K))
  change 1 = (bar K u)⁻¹ * action K σ (bar K u)
  rw [h, inv_mul_cancel]

theorem bar_injective : Function.Injective (bar K) :=
  Units.map_injective (algebraMap K (AlgebraicClosure K)).injective

/-- The geometric component of a cycle descends to the base field. -/
theorem descends [CharZero K] {x} (h : (points K).IsCycle x) : ∃ u, bar K u = x.2 := by
  have hfix : ∀ σ : GaloisSide K, σ (x.2 : AlgebraicClosure K) = x.2 := by
    intro σ
    have hσ : 1 = x.2⁻¹ * action K σ x.2 := h.2.2 σ
    exact congrArg Units.val (inv_mul_eq_one.mp hσ.symm).symm
  obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (x.2 : AlgebraicClosure K)).2 hfix
  have ha : a ≠ 0 := by
    intro he
    exact x.2.ne_zero (e.symm.trans (he ▸ map_zero _))
  exact ⟨Units.mk0 a ha, Units.ext e⟩

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- Dual complex `[ℂˣ → 1]`, with the split Weil action. -/
def parameters : TorusComplex (localWeilGroup F) ℂˣ PUnit.{1} := TorusComplex.parameters 1

private def character {y} (h : (parameters F).IsCycle y) : localWeilGroup F →ₜ* ℂˣ where
  toFun := y.1
  map_mul' := h.2.1
  map_one' := by
    have e : y.1 (1 * 1) = y.1 1 * y.1 1 := h.2.1 1 1
    exact mul_left_cancel (by rw [← e, one_mul, mul_one])
  continuous_toFun := h.1

private def lift (a : F.Carrierˣ) := (weilToUnits_surjective F a).choose

private theorem lift_spec (a : F.Carrierˣ) : weilToUnits F (lift F a) = a :=
  (weilToUnits_surjective F a).choose_spec

/-- Transport along geometric reciprocity, independent of the chosen lift. -/
theorem transport_eq (g : localWeilGroup F →ₜ* ℂˣ) (a : F.Carrierˣ) (w : localWeilGroup F)
    (hw : weilToUnits F w = a) :
    weilCandidateCharacterEquiv F.canonicalTopologicalData (localResidueDegree F) (geometric F)
      g a = g w := by
  subst a
  change abelianizationLift g ((geometric F).symm
    (geometric F (WeilQuotients.projection (localResidueDegree F) w))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

private def value (x : (GaloisSide F.Carrier → PUnit.{1}) × (AlgebraicClosure F.Carrier)ˣ)
    (y : (localWeilGroup F → ℂˣ) × PUnit.{1}) : ℂˣ :=
  y.1 (lift F (Function.invFun (bar F.Carrier) x.2))

private theorem value_eq {x y} {a : F.Carrierˣ} (ha : bar F.Carrier a = x.2)
    (h : (parameters F).IsCycle y) : value F x y =
    weilCandidateCharacterEquiv F.canonicalTopologicalData (localResidueDegree F) (geometric F)
      (character F h) a := by
  rw [transport_eq F _ _ _ (lift_spec F a)]
  unfold value
  rw [← ha, Function.leftInverse_invFun bar_injective a]
  rfl

/-- The split one-dimensional pairing on all cycles of the two complexes. -/
def pairing : TorusComplex.Pairing (points F.Carrier) (parameters F) where
  pair := value F
  mul_left x x' y hx hx' _ hy := by
    obtain ⟨a, ha⟩ := descends hx
    obtain ⟨b, hb⟩ := descends hx'
    have hab : bar F.Carrier (a * b) = (x * x').2 := by rw [map_mul, ha, hb]; rfl
    rw [value_eq F hab hy, value_eq F ha hy, value_eq F hb hy, map_mul]
  mul_right _ _ _ _ _ _ _ := rfl
  change_left x y u _ _ _ := by
    change y.1 (lift F (Function.invFun (bar F.Carrier) (x.2 * 1))) = _
    rw [mul_one]; rfl
  change_right x y u _ _ _ := by
    let w := lift F (Function.invFun (bar F.Carrier) x.2)
    change y.1 w * (u⁻¹ * u) = y.1 w
    rw [inv_mul_cancel, mul_one]

/-- Evaluation can use any Weil lift of the rational unit. -/
theorem pairing_apply (a : F.Carrierˣ) (g : localWeilGroup F →ₜ* ℂˣ)
    (w : localWeilGroup F) (hw : weilToUnits F w = a) :
    (pairing F).pair (1, bar F.Carrier a) (g, 1) = g w := by
  change g (lift F (Function.invFun (bar F.Carrier) (bar F.Carrier a))) = _
  rw [Function.leftInverse_invFun bar_injective a, ← transport_eq F g _ _ (lift_spec F a),
    transport_eq F g _ w hw]

end SplitPairing

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

variable (H : Graph (localWeilGroup F))

/-- The cocycle on the dual side is the inverse of the graph character. -/
def dualCharacter : localWeilGroup F →ₜ* ℂˣ := ((graphEquiv _).symm H).val⁻¹

/-- Paired cycles for the relative invariant of `x` and `y`. -/
def pairedCycles (x y : F.Carrierˣ) : PairingTerm F.Carrier where
  U := PUnit.{1}
  S := (AlgebraicClosure F.Carrier)ˣ
  Sdual := ℂˣ
  Udual := PUnit.{1}
  X := SplitPairing.points F.Carrier
  Y := SplitPairing.parameters F
  pairing := SplitPairing.pairing F
  geometric := (1, SplitPairing.bar F.Carrier (x / y))
  dual := (dualCharacter F H, 1)
  geometric_cycle := SplitPairing.bar_cycle _
  dual_cycle := ⟨(dualCharacter F H).continuous, map_mul _, fun _ => Subsingleton.elim _ _⟩

/-- There are no roots for the split multiplicative group. -/
def bifactor : Bifactor F.Carrier F.Carrierˣ where
  roots _ := { Orbit := Empty, term := Empty.elim }
  cycles := pairedCycles F H

/-- The unit-valued row factor pulled back from square classes. -/
def normalizedFactor : F.Carrierˣ →ₜ* ℂˣ :=
  ((squareClassEquiv F.Carrier).symm (weilDatumEquiv F H)).val

theorem normalizedFactor_val (x : F.Carrierˣ) :
    (normalizedFactor F H x : ℂ) = factor (weilDatumEquiv F H) x := rfl

theorem deltaImp_eq (x y : F.Carrierˣ) :
    (pairedCycles F H x y).deltaImp = normalizedFactor F H (x / y) := by
  obtain ⟨w, hw⟩ := weilToUnits_surjective F (x / y)
  change ((SplitPairing.pairing F).pair (1, SplitPairing.bar F.Carrier (x / y))
    (dualCharacter F H, 1))⁻¹ = _
  rw [SplitPairing.pairing_apply F _ _ w hw]
  let g := (graphEquiv _).symm H
  have h : (g.val w, w) ∈ H.val := by
    have hm : (g.val w, w) ∈ (graphEquiv _ g).val := (graph_mem _ _ _ _).mpr rfl
    rwa [show graphEquiv _ g = H from (graphEquiv _).apply_symm_apply H] at hm
  change ((g.val w)⁻¹)⁻¹ = _
  rw [inv_inv]
  apply Units.ext
  rw [normalizedFactor_val, ← hw]
  exact (mem_iff_factor F H _ w).mp h

theorem deltaII_eq (x : F.Carrierˣ) : ((bifactor F H).roots x).deltaII = 1 := by
  apply Finset.prod_eq_one
  exact fun i _ => Empty.elim i

theorem bifactor_relative (x y : F.Carrierˣ) :
    (bifactor F H).relative x y = normalizedFactor F H (x / y) := by
  rw [Bifactor.relative, deltaII_eq, deltaII_eq, inv_one, one_mul, one_mul]
  exact deltaImp_eq F H x y

theorem isFactor : (bifactor F H).IsFactor (normalizedFactor F H) := by
  intro x y
  rw [bifactor_relative, map_div, div_eq_mul_inv]

theorem transitive : (bifactor F H).Transitive := by
  intro x y z
  simp only [bifactor, deltaImp_eq, ← map_mul, div_mul_div_cancel]

/-- Normalization at the identity singles out the factor in the transfer row. -/
theorem normalized_unique {Δ : F.Carrierˣ → ℂˣ} (h : (bifactor F H).IsFactor Δ)
    (h₁ : Δ 1 = 1) : Δ = normalizedFactor F H := by
  funext x
  simpa only [h₁, inv_one, mul_one, bifactor_relative, div_one] using h x 1

end Langlands.Endoscopy.SimultaneousTransfer.Inversion
