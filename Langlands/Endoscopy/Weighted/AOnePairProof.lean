import Langlands.Endoscopy.Weighted.AOnePair
import Langlands.Endoscopy.Weighted.PairedToralLabelProof
import Langlands.Endoscopy.Nonstandard.LatticeCoefficientAOneProof
import Mathlib.RingTheory.Flat.Basic

/-! # Proof of paired split rank one transport -/

noncomputable section

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Nonstandard.AOne
open Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted.AOnePair

private theorem pull_double (i : ℤ) :
    doubling.pull (ratMap ℤ i) = ratMap ℤ (i + i) := by
  change (2 : ℚ) • ratMap ℤ i = _
  rw [two_smul, map_add]

private theorem indices : firstIndex doubling = 2 ∧ secondIndex doubling = 1 := by
  let f : ℤ →+ based.XQ := (ratMap ℤ).toAddMonoidHom
  let g := doubling.pull.toLinearMap.toAddMonoidHom.comp f
  have hf : Function.Injective f := Module.Flat.tensorProduct_mk_injective ℤ ℤ ℚ
  have h₁ : firstLattice based = (AddSubgroup.zmultiples (1 : ℤ)).map f := by
    rw [Int.zmultiples_one, AddSubgroup.map_top]
    rfl
  have h₂ : secondLattice doubling = (AddSubgroup.zmultiples (2 : ℤ)).map f := by
    have h : g 1 = f 2 := pull_double 1
    change g.range = _
    rw [AddMonoidHom.map_zmultiples, ← h, ← AddMonoidHom.map_zmultiples,
      Int.zmultiples_one, AddSubgroup.map_top]
  unfold firstIndex secondIndex
  rw [h₁, h₂, AddSubgroup.relIndex_map_map_of_injective _ _ hf,
    AddSubgroup.relIndex_map_map_of_injective _ _ hf]
  simp

variable {R : Type*} [Field R]

private theorem units (h : (2 : R) ≠ 0) : ToralUnits doubling R := by
  simp [ToralUnits, indices.1, indices.2, h]

private theorem transport_point (h : ToralUnits doubling R) (x : R) :
    toralTransport doubling R h (point x) = point (2 * x) := by
  apply LinearMap.ext
  intro i
  change ℤ at i
  rw [toralTransport_eval h (point x) (pull_double i)]
  change ((i : ℤ) + i) • x = (i : ℤ) • (2 * x)
  rw [add_smul, two_mul, smul_add]

private theorem regular (h : (2 : R) ≠ 0) {x : R} (hx : x ≠ 0) :
    ToralRegular (point x) := by
  intro i
  change Bool at i
  change (if (i : Bool) then (2 : ℤ) else -2) • x ≠ 0
  split <;> simp [zsmul_eq_mul, h, hx]

variable {k F : Type*} [Field k] [Finite k] [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem lift_two (A : FieldFrame k F) (h : (2 : k) ≠ 0) : (2 : F) ≠ 0 := by
  intro he
  have e : (2 : FML.ringOfIntegers F) = 0 := Subtype.ext he
  apply h
  let f := A.residue.toRingHom.comp (IsLocalRing.residue (FML.ringOfIntegers F))
  simpa only [map_ofNat, map_zero] using congrArg f e

private theorem power_ne_zero (A : FieldFrame k F) (n : ℤ) :
    A.uniformizer ^ n ≠ 0 := by
  rw [Ne, ← FML.ord_eq_top_iff, A.ord_uniformizer_zpow]
  simp

private theorem leading (A : FieldFrame k F) (n : ℤ) :
    ToralLeading A.splitGrading (point (A.uniformizer ^ n)) n (point (1 : k)) := by
  have hx := power_ne_zero A n
  have hm : A.uniformizer ^ n ∈ A.splitGrading.piece (n : ℚ) := by
    change ((n : ℚ) : WithTop ℚ) ≤ WithTop.map (fun z : ℤ => (z : ℚ))
      (FML.ord F (A.uniformizer ^ n))
    rw [A.ord_uniformizer_zpow, WithTop.map_coe]
  let u : A.splitGrading.piece (n : ℚ) := ⟨A.uniformizer ^ n, hm⟩
  have hu : A.splitGrading.reduce n u = 1 := by
    change A.residue (IsLocalRing.residue (FML.ringOfIntegers F)
      ⟨A.uniformizer ^ n * A.uniformizer ^ (-⌊(n : ℚ)⌋), _⟩) = 1
    have e (h) : (⟨A.uniformizer ^ n * A.uniformizer ^ (-⌊(n : ℚ)⌋), h⟩ :
        FML.ringOfIntegers F) = 1 := by
      apply Subtype.ext
      change A.uniformizer ^ n * A.uniformizer ^ (-⌊(n : ℚ)⌋) = 1
      rw [Int.floor_intCast, zpow_neg, mul_inv_cancel₀ hx]
    rw [e, map_one, map_one]
  constructor
  · intro he
    have he' := LinearMap.congr_fun he (1 : ℤ)
    change (1 : ℤ) • (1 : k) = 0 at he'
    simp at he'
  · intro i
    change ℤ at i
    refine ⟨(A.splitGrading.piece n).zsmul_mem hm (i : ℤ), ?_⟩
    change A.splitGrading.reduce n ((i : ℤ) • u) = (i : ℤ) • (1 : k)
    rw [map_zsmul, hu]

private theorem realizes (A : FieldFrame k F) (n : ℤ) (h : (2 : k) ≠ 0) : Realizes A n := by
  have hF := lift_two A h
  have tx := transport_point (units hF) (A.uniformizer ^ n)
  have h₁ : HasToralLabel A.splitGrading (point (A.uniformizer ^ n))
      [((n : ℚ), point (1 : k))] := by
    have he : remainingRoots Set.univ (point (1 : k)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun i hi => regular h one_ne_zero i hi.2
    refine ⟨regular hF (power_ne_zero A n), leading A n, 0, ?_, ?_⟩
    · simp [he, ToralProjection]
    · exact ⟨rfl, he⟩
  refine ⟨units hF, tx, h₁, ?_⟩
  have h₂ := ((pairedToralLabel doubling A.splitGrading (units hF) (units h)
    (point (A.uniformizer ^ n))).2 _).mp h₁
  simpa only [tx, transportLabel, List.map_cons, List.map_nil, Prod.map_apply, id_eq,
    transport_point, mul_one] using h₂

/-- The two split charts realize the same transported vectors at every integer depth. -/
theorem aOnePair {k F L : Type*} [Field k] [Finite k] [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (A : FieldFrame k F) (B : FieldFrame k L) (n : ℤ) : AOnePairStatement A B n := by
  intro hp
  have p := CharP.prime_ringChar k
  have hd : ¬ ringChar k ∣ 2 := fun h => hp ((Nat.prime_dvd_prime_iff_eq p Nat.prime_two).mp h)
  have h : (2 : k) ≠ 0 := by
    rw [← Nat.cast_two, Ne, CharP.cast_eq_zero_iff k (ringChar k)]
    exact hd
  refine ⟨A.card.trans B.card.symm, indices.1, indices.2, ?_, coefficient.2.1,
    ⟨units h, ?_⟩, realizes A n h, realizes B n h⟩
  · rw [GoodPrime, indices.1, indices.2]
    exact ⟨p, hd, p.not_dvd_one⟩
  · simp [transportLabel, transport_point]

end Langlands.Endoscopy.Weighted.AOnePair
