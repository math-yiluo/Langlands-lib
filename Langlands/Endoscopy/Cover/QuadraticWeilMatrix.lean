import Langlands.Endoscopy.Cover.QuadraticWeilTransfer
import Langlands.Endoscopy.Data.SL2EllipticTorusProof

/-! # Matrix realizations of parameters for the quadratic relative Weil group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative Data.SL2EllipticTorus
open scoped Classical MatrixGroups QuadraticAlgebra
attribute [local instance] quadraticSmul quadraticAction

open Parameter

variable {F : Type} [Field F] (d : F) (u : Fˣ)
local notation "W" => Relative d u
local notation "q₀" => parity d u

theorem parity_index : (parity d u).ker.index = 2 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr
    (NormalizedTwoCocycle.Extension.projection_surjective _), Subgroup.card_top,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The Weyl element on the nonidentity coset, with the pinning of `SL2EllipticTorus`. -/
def relativeSection : W →* ComplexGL 3 := weylHom (parity d u).ker (parity_index d u)

theorem relativeSection_act (w : W) (t : SL2.Dual) :
    relativeSection d u w * SL2.j t * (relativeSection d u w)⁻¹ =
      SL2.j (dualAct q₀ latticeSign w t) := by
  rw [relativeSection, weylHom_apply, dualAct_parity]
  have he : w ∈ (parity d u).ker ↔ w.right = 1 := Iff.rfl
  by_cases hw : w.right = 1
  · rw [ite_eq_left (he.mpr hw), ite_eq_left hw, inv_one, one_mul, mul_one]
  · rw [ite_eq_right (mt he.mp hw), ite_eq_right hw]
    exact weyl_conj_torus (t (ofAdd 1))

variable {d u} {c : Relative d u → SL2.Dual}

/-- In the LS comparison order, the ambient matrix is the inverse cocycle times the section. -/
def relativeMatrix (h : IsDualCocycle (parity d u) latticeSign c) : W →* ComplexGL 3 :=
  MonoidHom.mk' (fun w => (SL2.j (c w))⁻¹ * relativeSection d u w) (by
    intro w v
    rw [h w v, mul_comm (c w), map_mul, ← relativeSection_act, map_mul]
    group)

theorem relativeMatrix_apply (h : IsDualCocycle (parity d u) latticeSign c) (w : W) :
    relativeMatrix h w = (SL2.j (c w))⁻¹ * relativeSection d u w := rfl

theorem relativeMatrix_mem (h : IsDualCocycle (parity d u) latticeSign c) (w : W) :
    relativeMatrix h w ∈ dualGroup :=
  dualGroup.mul_mem (dualGroup.inv_mem (torus_mem _)) (weylHom_mem _ _ _)

private theorem j_injective : Function.Injective SL2.j := by
  intro a b hab
  have h : a (ofAdd 1) = b (ofAdd 1) := torus_injective hab
  apply MonoidHom.ext
  intro x
  have he : (ofAdd (1 : ℤ)) ^ x.toAdd = x := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  simpa only [← map_zpow, he] using congrArg (fun t => t ^ x.toAdd) h

theorem relativeMatrix_conj_iff (h : IsDualCocycle (parity d u) latticeSign c)
    {a : W → SL2.Dual} (ha : IsDualCocycle q₀ latticeSign a) (t : SL2.Dual) (w : W) :
    relativeMatrix h w = SL2.j t * relativeMatrix ha w * (SL2.j t)⁻¹ ↔
      c w = a w * (dualAct q₀ latticeSign w t * t⁻¹) := by
  have e : SL2.j t * relativeMatrix ha w * (SL2.j t)⁻¹ =
      (SL2.j (a w * (dualAct q₀ latticeSign w t * t⁻¹)))⁻¹ * relativeSection d u w := by
    rw [relativeMatrix_apply, mul_left_comm (a w), map_mul, map_mul, map_inv SL2.j t,
      ← relativeSection_act]
    group
  rw [e, relativeMatrix_apply, mul_left_inj, inv_inj, j_injective.eq_iff]

variable [Fact (¬ IsSquare d)] {χ : (Extension d)ˣ →* ℂˣ}

/-- The normalized ambient homomorphism for χ-data on the elliptic torus. -/
def relativeChiMatrix (u : Fˣ) (χ : (Extension d)ˣ →* ℂˣ) : Relative d u →* ComplexGL 3 :=
  relativeMatrix (relativeParameter_cocycle d u (inverseRestriction χ))

theorem relativeChiMatrix_apply (hχ : IsChi d χ) (w : W) :
    relativeChiMatrix u χ w = torus (chiValue d u χ w) * relativeSection d u w := by
  rw [relativeChiMatrix, relativeMatrix_apply, relativeParameter_chi d u hχ]
  change (torus ((chiValue d u χ w)⁻¹ ^ (1 : ℤ)))⁻¹ * _ = _
  rw [zpow_one, map_inv, inv_inv]

variable [CharZero F] (hl : LocalClasses d) (hu : u ∉ normSubgroup d)

include hl hu in
theorem relativePair_eq_iff_conj (h : IsDualCocycle (parity d u) latticeSign c)
    (θ : Torus d →* ℂˣ) :
    relativePair d u c = θ ↔ ∃ t : SL2.Dual, ∀ w,
      relativeMatrix h w = SL2.j t * relativeMatrix (relativeParameter_cocycle d u θ) w *
        (SL2.j t)⁻¹ := by
  simp only [relativePair_eq_iff hl hu h, relativeMatrix_conj_iff]

variable [TopologicalSpace (Relative d u)] [IsTopologicalGroup (Relative d u)]
  (C : SL2.Choice d (Relative d u)) {s : Fˣ} (hc : SL2.IsChoice C χ s)
  (hi : C.lift = unitLift d u)

include hc hi in
omit [CharZero F] in
theorem sectionH_relative : SL2.sectionH C = ⇑(relativeSection d u) := by
  have hle : (parity d u).ker ≤ C.q.ker := by
    intro w hw
    have he : C.lift w.left = w := by
      rw [hi]
      exact NormalizedTwoCocycle.Extension.ext rfl (show w.right = 1 from hw).symm
    exact he ▸ hc.lift_mem w.left
  let : C.q.ker.FiniteIndex := ⟨by rw [C.index]; decide⟩
  have e := Subgroup.eq_of_index_dvd_index hle ((parity_index d u).trans C.index.symm).dvd
  funext w
  rw [SL2.sectionH, relativeSection, weylHom_apply, weylHom_apply, e]

include hc hi hl hu in
/-- A comparison gives the inverse restriction of χ precisely when the ambient matrix
part is one fixed torus conjugate of the normalized χ-data homomorphism. -/
theorem relativePair_ambient_iff (hχ : IsChi d χ)
    (h : IsDeltaIIITwoCocycle (SL2.D C) C.P C.b C.PH C.bH C.ρ C.ρ C.q C.weilChi
      SL2.j C.x SL2.xH 1 (SL2.sectionH C) c) :
    relativePair d u c = inverseRestriction χ ↔ ∃ t : SL2.Dual, ∀ w,
      SL2.ambientPartHom C c h w = SL2.j t *
        (torus (chiValue d u χ w) * SL2.sectionH C w) * (SL2.j t)⁻¹ := by
  have hco := SL2.cocycleLaw C c h
  simp only [IsDualCocycle, relativeChoice_act C hc hi] at hco
  rw [relativePair_eq_iff_conj hl hu hco]
  apply exists_congr
  intro t
  apply forall_congr'
  intro w
  change relativeMatrix hco w = SL2.j t * relativeChiMatrix u χ w * _ ↔
    (SL2.j (c w))⁻¹ * SL2.sectionH C w = _
  rw [relativeChiMatrix_apply hχ, relativeMatrix_apply, sectionH_relative C hc hi]

end Langlands.Endoscopy.Cover.EndoscopicSL2
