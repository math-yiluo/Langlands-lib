import Langlands.Endoscopy.Weighted.SignedEnlargement

/-! # Cancellation of inversions in the multiplication law of a common cycle -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal

variable {G U V A : Type*} [Group G] [CommGroup U] [CommGroup V] [CommGroup A]
  {C : TorusComplex G U V}

namespace TorusEnlargement
variable (E : TorusEnlargement C A)

/-- Fill the auxiliary cochain from the point, with unit auxiliary point. -/
def fill (x : G → U) (v : V) : (G → U × A) × (V × A) :=
  (fun g => (x g, E.right g v), v, 1)

theorem fill_cycle_iff (x : G → U) (v : V) : E.full.IsCycle (E.fill x v) ↔
    E.regular (E.fill x v).1 ∧ (∀ g, C.d (x g) = v⁻¹ * C.act₁ g v) ∧
    ∀ g h, x (g * h) = x g * (C.act₀ g (x h) * E.left g (E.right h v)) := by
  constructor
  · intro hx
    exact ⟨hx.1, fun g => congrArg Prod.fst (hx.2.2 g),
      fun g h => congrArg Prod.fst (hx.2.1 g h)⟩
  · rintro ⟨hr,hv,hx⟩
    refine ⟨hr,fun g h => Prod.ext (hx g h) ?_,fun g => Prod.ext (hv g) ?_⟩
    · change E.right (g * h) v = E.right g v * E.act g (E.right h v)
      have he : C.act₁ h v = v * C.d (x h) := (inv_mul_eq_iff_eq_mul.mp (hv h).symm)
      rw [E.right_mul, he, map_mul, E.kills, mul_one, mul_comm]
    · change E.right g v = (1 : A)⁻¹ * (E.act g 1 * E.right g v)
      rw [inv_one,map_one,one_mul,one_mul]

end TorusEnlargement

namespace RootSigns.Coordinates
variable {I K : Type*} [CommGroup K] [Fintype I] {s : RootSigns G I} {a : G →* MulAut K}
  (r : s.Coordinates a C)

/-- The roots inverted at the first step and restored in the composite. -/
def cancelled (v : V) (g h : G) : U :=
  ∏ i, if s.neg g i && s.neg h (s.back g i) then (r.coroot i (r.root i v))⁻¹ else 1

theorem cancelled_none (v : V) (g h : G) (hn : ∀ i, s.neg h i = false) :
    r.cancelled v g h = 1 := by simp [cancelled,hn]

theorem cancelled_single (v : V) (g h : G) (i : I) (hn : ∀ k, s.neg h k = true ↔ k = i) :
    r.cancelled v g h =
      if s.neg g (s.perm g i) then (r.coroot (s.perm g i) (r.root (s.perm g i) v))⁻¹ else 1 := by
  classical
  unfold cancelled
  rw [Finset.prod_eq_single (s.perm g i)]
  · simp [RootSigns.back,hn]
  · intro j _ hj
    have he : s.back g j ≠ i := fun h' => hj ((s.perm g).symm_apply_eq.mp h')
    simp [hn,he]
  · simp

theorem left_right (g h : G) (v : V) :
    r.left g (r.right h v) = r.cancelled (C.act₁ (g * h) v) g h := by
  simp only [left, MonoidHom.inv_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    inversion,MonoidHom.coe_mk, OneHom.coe_mk, ← Finset.prod_inv_distrib, cancelled]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [RootSigns.act_apply, map_mul, MulAut.mul_apply, r.root_eq]
  simp only [right, MonoidHom.coe_mk, OneHom.coe_mk]
  cases hg : s.neg g i <;> cases hh : s.neg h (s.back g i) <;> simp

theorem left_right_of_point {x : G → U} {v : V}
    (hv : ∀ g, C.d (x g) = v⁻¹ * C.act₁ g v) (g h : G) :
    r.left g (r.right h v) = r.cancelled v g h := by
  rw [r.left_right, inv_mul_eq_iff_eq_mul.mp (hv (g * h)).symm]
  simp only [cancelled, map_mul, r.kills, mul_one]

/-- No regularity condition on the extra cochain in the common complex. -/
abbrev common := r.enlarge (fun _ => True) trivial

theorem cycle_iff (x : G → U) (v : V) : r.common.full.IsCycle (r.common.fill x v) ↔
    C.regular x ∧ (∀ g, C.d (x g) = v⁻¹ * C.act₁ g v) ∧
    ∀ g h, x (g * h) = x g * (C.act₀ g (x h) * r.cancelled v g h) := by
  rw [TorusEnlargement.fill_cycle_iff]
  change (C.regular x ∧ True) ∧ _ ∧ (∀ g h, x (g * h) =
    x g * (C.act₀ g (x h) * r.left g (r.right h v))) ↔ _
  rw [and_true]
  exact and_congr_right fun _ => and_congr_right fun hv => by
    simp only [r.left_right_of_point hv]

/-- It suffices to check the multiplication law with a generator on the right. -/
theorem cycle_of_generators (T : Set G) (hT : Submonoid.closure T = ⊤)
    (x : G → U) (v : V) (hr : C.regular x) (h1 : x 1 = 1)
    (hv : ∀ g, C.d (x g) = v⁻¹ * C.act₁ g v)
    (hm : ∀ g h, h ∈ T → x (g * h) = x g * (C.act₀ g (x h) * r.cancelled v g h)) :
    r.common.full.IsCycle (r.common.fill x v) := by
  let E := r.common
  let y := (E.fill x v).1
  let D := E.full
  have hy : y 1 = 1 := Prod.ext h1 (E.right_one v)
  let L : Submonoid G :=
    { carrier := {h | ∀ g, y (g * h) = y g * D.act₀ g (y h)}
      one_mem' := fun g => by simp [hy]
      mul_mem' := by
        intro h k hh hk g
        rw [← mul_assoc,hk,hh,hk h,map_mul,map_mul,MulAut.mul_apply,mul_assoc] }
  have ht : T ⊆ L := by
    intro h hh g
    refine Prod.ext ?_ ?_
    · change x (g * h) = x g * (C.act₀ g (x h) * r.left g (r.right h v))
      rw [r.left_right_of_point hv,hm g h hh]
    · change E.right (g * h) v = E.right g v * E.act g (E.right h v)
      rw [E.right_mul, inv_mul_eq_iff_eq_mul.mp (hv h).symm, map_mul, E.kills, mul_one, mul_comm]
  have hL : ⊤ ≤ L := hT ▸ (Submonoid.closure_le.mpr ht)
  apply (r.cycle_iff x v).mpr
  refine ⟨hr,hv,fun g h => ?_⟩
  have he : x (g * h) = x g * (C.act₀ g (x h) * r.left g (r.right h v)) :=
    congrArg Prod.fst (hL (show h ∈ (⊤ : Submonoid G) from trivial) g)
  rwa [r.left_right_of_point hv] at he

end RootSigns.Coordinates
end Langlands.Endoscopy.Weighted
