import Langlands.Endoscopy.Cover.EndoscopicSL2Weil

/-! # Evaluation of the quadratic LS and induced cochains -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative NormalizedTwoCocycle.Extension
open LocalClassField
open scoped Classical QuadraticAlgebra
attribute [local instance] quadraticSmul quadraticAction

variable {F : Type} [Field F] (d : F) (u : Fˣ)
local notation "W" => Relative d u
local notation "q" => parity d u
local notation "j₀" => flipLift d u
local notation "i₀" => unitLift d u
local notation "R₀" => ({2,-2} : Finset ℤ)

private theorem sign_apply (s : ℤˣ) (a : ℤ) : latticeSign s a = (s : ℤ) * a := rfl

private theorem qj : q j₀ = -1 := rfl

private theorem left_mul (w v : W) : (w * v).left =
    w.left * (if w.right = 1 then v.left else star v.left) *
      (if w.right = 1 ∨ v.right = 1 then 1 else scalarUnits d u) := rfl

private theorem flip_sq : j₀ * j₀ = i₀ (scalarUnits d u) := by
  apply NormalizedTwoCocycle.Extension.ext
  · rw [left_mul]
    simp [flipLift, unitLift]
  · simp [flipLift, unitLift]

private theorem plus_eq (a : ℤ) (ha : a ∈ R₀) (w : W) :
    w ∈ plusStabilizer q latticeSign a ↔ q w = 1 := by
  change latticeSign (q w) a = a ↔ _
  rcases Int.units_eq_one_or (q w) with h | h <;> fin_cases ha <;> norm_num [h,sign_apply]

private theorem pm_all (a : ℤ) (w : W) : w ∈ pmStabilizer q latticeSign a := by
  change latticeSign (q w) a = a ∨ latticeSign (q w) a = -a
  rcases Int.units_eq_one_or (q w) with h | h <;> simp [h, sign_apply]

private theorem even_eq (w : W) (h : q w = 1) : w = i₀ w.left :=
  NormalizedTwoCocycle.Extension.ext rfl h

private theorem one_or_flip (w : W) :
    sectionMap (quadraticClass d u) w.right ∈ ({1,j₀} : Set W) := by
  rcases Int.units_eq_one_or w.right with h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (show sectionMap _ w.right = j₀ by rw [h])

private theorem coset_iff (w t : W) :
    t ∈ ({1,j₀} : Set W) ∧ w * t⁻¹ ∈ plusStabilizer q latticeSign 2 ↔
      t = sectionMap (quadraticClass d u) w.right := by
  rw [plus_eq d u 2 (by simp), map_mul, map_inv, mul_inv_eq_one]
  constructor
  · rintro ⟨ht,h⟩
    change w.right = t.right at h
    rw [h]
    rcases ht with ht | ht
    · rw [ht]; rfl
    · rw [show t = j₀ from ht]; rfl
  · rintro rfl
    exact ⟨one_or_flip d u w,rfl⟩

private theorem choices : IsChiChoice q latticeSign R₀ {2} (fun _ => {1})
    (fun _ => 1) (fun _ => j₀) := by
  constructor
  · simp
  · intro b hb
    refine ⟨2, ⟨by simp, 1, ?_⟩, fun a ha => Finset.mem_singleton.mp ha.1⟩
    simpa using hb
  · intro a _
    refine ⟨Set.subset_univ _, fun w _ => ⟨1, ⟨by simp, pm_all d u a _⟩, ?_⟩⟩
    intro t ht
    simpa using ht.1
  · exact fun _ _ => Subgroup.one_mem _
  · intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    refine ⟨fun t _ => pm_all d u _ _, fun w _ => ⟨_, (coset_iff d u w _).mpr rfl, ?_⟩⟩
    exact fun t ht => (coset_iff d u w t).mp ht

private theorem coset_value {G : Type} [Group G] (H : Subgroup G) (S : Set G)
    (w t : G) (h : ∀ v, v ∈ S ∧ w * v⁻¹ ∈ H ↔ v = t) : cosetRep H S w = t := by
  have he : ∃ v, v ∈ S ∧ w * v⁻¹ ∈ H := ⟨t,(h t).mpr rfl⟩
  rw [cosetRep, dite_eq_left he]
  exact (h _).mp he.choose_spec

private theorem inner_coset (w : W) :
    cosetCocycle (plusStabilizer q latticeSign 2) {1,j₀} 1 w = i₀ w.left := by
  rw [cosetCocycle, one_mul, coset_value _ _ _ _ (coset_iff d u w), mul_inv_eq_iff_eq_mul]
  exact (inl_mul_sectionMap (quadraticClass d u) w).symm

private theorem outer_coset (w : W) :
    cosetCocycle (pmStabilizer q latticeSign 2) (↑({1} : Finset W)) 1 w = w := by
  have h (t : W) : t ∈ (↑({1} : Finset W) : Set W) ∧
      w * t⁻¹ ∈ pmStabilizer q latticeSign 2 ↔ t = 1 := by simp [pm_all]
  rw [cosetCocycle, one_mul, coset_value _ _ _ _ h, inv_one, mul_one]

private theorem same_gauge (p : ℤ → Prop) (s : ℤˣ) :
    gaugeSign latticeSign (LinearMap.mul ℤ ℤ) R₀ p p s = 1 := by
  unfold gaugeSign
  apply Finset.prod_eq_one
  intro b hb
  rw [Finset.mem_filter] at hb
  tauto

theorem chiValue_eq (χ : (Extension d)ˣ →* ℂˣ) (w : W) : chiValue d u χ w = χ w.left ^ 2 := by
  unfold chiValue chiCochain
  simp only [same_gauge, Finset.prod_singleton, orbitCochain, outer_coset, chiSection,
    inner_coset, map_one, inv_one, Module.End.one_apply, MonoidHom.mul_apply,
    MonoidHom.one_apply, one_mul, weilChi, ite_true]
  change χ w.left ^ (2 : ℤ) = _
  norm_cast

private theorem induced_law (η : (Extension d)ˣ →* ℂˣ) :
    ∃ hi : (q).ker.index = 2, ∀ w v, inducedTwist d u η (w * v) =
      inducedTwist d u η w * inducedAction (q).ker hi w (inducedTwist d u η v) := by
  have hi : (q).ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (projection_surjective _),
      Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units_int]
  have he : star (scalarUnits d u) = scalarUnits d u := by
    apply Units.ext
    rw [Units.coe_star, scalarUnits_val]
    ext <;> simp
  refine ⟨hi, ?_⟩
  intro w v
  have hr : (w * v).right = w.right * v.right := rfl
  simp only [inducedTwist, left_mul, hr]
  rcases Int.units_eq_one_or w.right with hw | hw <;>
    rcases Int.units_eq_one_or v.right with hv | hv <;>
    apply Prod.ext <;>
    simp [inducedAction, hw, hv, star_mul', he] <;> ac_rfl

variable [Fact (¬ IsSquare d)] (hu : u ∉ normSubgroup d)
  (χ : (Extension d)ˣ →* ℂˣ) (hχ : IsChi d χ)

include hu hχ in
private theorem chi_scalar : χ (scalarUnits d u) = -1 := by
  apply Units.ext
  unfold EllipticSL2.normSubgroup at hu
  rw [hχ, normSign, ite_eq_right hu]
  rfl

include hu hχ in
private theorem chi_odd_sq (w : W) (hw : w.right = -1) : χ (w * w).left = -1 := by
  rw [left_mul]
  simp [hw, hχ.conjugate, chi_scalar d u hu χ hχ]

include hu hχ in
private theorem datum : IsWeilChiDatum q latticeSign R₀ (weilChi d u χ) := by
  constructor
  · intro a ha w hw v _
    have h : w.right = 1 := (plus_eq d u a ha w).mp hw
    unfold weilChi
    rw [left_mul]
    fin_cases ha <;> simp [h, mul_comm]
  · intro a ha w _
    fin_cases ha <;> norm_num [weilChi]
  · intro a ha w v hv
    obtain ⟨b, rfl⟩ : ∃ b, i₀ b = v := ⟨_, (even_eq d u v ((plus_eq d u a ha v).mp hv)).symm⟩
    rw [unitLift, conjugate_inl, sign_apply]
    rcases Int.units_eq_one_or w.right with hw | hw <;> fin_cases ha <;>
      norm_num [weilChi, parity, quadraticSmul_eq, hw, hχ.conjugate]
  · intro a ha w hw
    have ho : w.right = -1 := by
      rcases Int.units_eq_one_or w.right with h | h
      · fin_cases ha <;> norm_num [sign_apply, parity, h] at hw
      exact h
    unfold weilChi
    rw [chi_odd_sq d u hu χ hχ w ho]
    fin_cases ha <;> norm_num

include hu hχ in
private theorem chi_law (w v : W) : chiValue d u χ (w * v) =
    chiValue d u χ w * (if q w = 1 then chiValue d u χ v else (chiValue d u χ v)⁻¹) := by
  simp only [chiValue_eq, left_mul]
  rcases Int.units_eq_one_or w.right with hw | hw <;>
    rcases Int.units_eq_one_or v.right with hv | hv <;>
    simp [hw, hv, parity, hχ.conjugate, chi_scalar d u hu χ hχ, mul_pow]

theorem thirdTwo_eq (η : (Extension d)ˣ →* ℂˣ) (y : (Extension d)ˣ) (h : IsChi d χ) :
    thirdTwo d u χ η y = inverseRestriction χ (hilbertMap d y) * η⁻¹ y := by
  rw [thirdTwo, chiValue_eq]
  change (rootParameter χ y * η y)⁻¹ = (χ (hilbertMap d y).val)⁻¹ * (η y)⁻¹
  rw [h.parameter, mul_inv]

theorem weil : WeilStatement := by
  intro F _ _ d _ u hu χ η hχ
  exact ⟨flip_sq d u, datum d u hu χ hχ, choices d u, chiValue_eq d u χ,
    chi_law d u hu χ hχ, induced_law d u η, fun y => thirdTwo_eq d u χ η y hχ⟩

end Langlands.Endoscopy.Cover.EndoscopicSL2
