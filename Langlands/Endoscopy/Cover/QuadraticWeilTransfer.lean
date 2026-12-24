import Langlands.Endoscopy.Cover.QuadraticWeilParameter
import Langlands.Endoscopy.TransferFactor.SL2Cocycle
import Langlands.Endoscopy.EllipticSL2.TateProduct

/-! # The elliptic SL₂ comparison with the relative Weil pairing -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative Data.SL2EllipticTorus
open scoped Classical MatrixGroups QuadraticAlgebra
attribute [local instance] quadraticSmul quadraticAction

variable {F : Type} [Field F] {d : F} [Fact (¬ IsSquare d)] {u : Fˣ}
  [TopologicalSpace (Relative d u)] (C : SL2.Choice d (Relative d u))

/-- Use the relative Weil pairing, leaving the two embeddings and all root data unchanged. -/
def relativeChoice : SL2.Choice d (Relative d u) := { C with pair := relativePair d u }

variable [IsTopologicalGroup (Relative d u)] {χ : (Extension d)ˣ →* ℂˣ} {s : Fˣ}
  (hc : SL2.IsChoice C χ s) (hi : C.lift = unitLift d u)

include hc hi in
private theorem ker_parity : (parity d u).ker = C.q.ker := by
  have hle : (parity d u).ker ≤ C.q.ker := by
    intro w hw
    have he : C.lift w.left = w := by
      rw [hi]
      exact NormalizedTwoCocycle.Extension.ext rfl (show w.right = 1 from hw).symm
    exact he ▸ hc.lift_mem w.left
  have hp : (parity d u).ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr
      (NormalizedTwoCocycle.Extension.projection_surjective _), Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  let : C.q.ker.FiniteIndex := ⟨by rw [C.index]; decide⟩
  exact Subgroup.eq_of_index_dvd_index hle (hp.trans C.index.symm).dvd

include hc hi in
/-- The section of the endoscopic torus forces the parity action on the dual. -/
theorem relativeChoice_act (w : Relative d u) (t : SL2.Dual) :
    dualAct C.q C.ρ w t = dualAct (parity d u) latticeSign w t := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := hc.exists_value
  obtain ⟨hs, _, _, _, _, _, _, _, _, hw⟩ := (SL2.comparison_iff C _).mp h
  obtain ⟨_, m, ⟨⟨l, ms, _, _, hl, hm⟩, ha⟩, _⟩ := hw w
  have hme : m = 1 := by
    cases l with
    | nil => cases hl; exact hm
    | cons a _ => exact a.val.elim
  have he : SL2.sectionH C w * SL2.j t * (SL2.sectionH C w)⁻¹ =
      SL2.j (dualAct C.q C.ρ w t) := by
    have h := ha t
    simp only [hme, inv_one, one_mul, mul_one] at h
    exact h
  apply hs.injective
  change SL2.j (dualAct C.q C.ρ w t) = SL2.j (dualAct (parity d u) latticeSign w t)
  have iffker : w ∈ C.q.ker ↔ w.right = 1 := by rw [← ker_parity C hc hi]; rfl
  rw [← he, SL2.sectionH, weylHom_apply, dualAct_parity]
  by_cases h : w.right = 1
  · rw [ite_eq_left (iffker.mpr h), ite_eq_left h, inv_one, one_mul, mul_one]
  · rw [ite_eq_right (mt iffker.mp h), ite_eq_right h]
    exact weyl_conj_torus (t (ofAdd 1))

variable [CharZero F] (hl : LocalClasses d) (hu : u ∉ normSubgroup d)

include hc hi hl hu in
theorem relativeChoice_pairing : IsTorusPairing C.q C.ρ (relativePair d u) := by
  have hp := relativePair_isTorusPairing hl hu
  constructor
  · intro a b ha hb
    simp only [IsDualCocycle, relativeChoice_act C hc hi] at ha hb
    exact hp.map_mul a b ha hb
  · intro t
    simp only [relativeChoice_act C hc hi]
    exact hp.coboundary t

include hc hi hl hu in
theorem relativeChoice_isChoice : SL2.IsChoice (relativeChoice C) χ s := by
  refine ⟨hc.roots_eq, hc.rank_one, hc.pairing, hc.symmetric, hc.sign, hc.rational, hc.aData,
    hc.a_eq, hc.chiData, hc.chi_eq, hc.lift_mem, hc.weil_eq, ?_⟩
  obtain ⟨_, hG, hH, hs, _, c, hm, _⟩ := hc.exists_value
  exact ⟨_, hG, hH, hs, relativeChoice_pairing C hc hi hl hu, c, hm, rfl⟩

include hc hi hl hu in
theorem relativeChoice_baseChange : SL2.BaseChange (relativeChoice C) := by
  intro c _ h x
  change IsDualCocycle C.q C.ρ c at h
  simp only [IsDualCocycle, relativeChoice_act C hc hi] at h
  change relativePair d u c (hilbertMap d x) = c (C.lift x) (ofAdd 1)
  rw [hi, relativePair_apply hl hu h]

variable (hχ : IsChi d χ)

include hc hi hl hu hχ in
theorem relativeChoice_torusTerm (z : Torus d) :
    SL2.HasValue (relativeChoice C) z (inverseRestriction χ z) ∧
      SL2.torusTerm (relativeChoice C) z = inverseRestriction χ z :=
  (sl2Transfer _ χ s hl hχ (relativeChoice_isChoice C hc hi hl hu) (SL2.cocycleLaw _)
    (relativeChoice_baseChange C hc hi hl hu)).1 z

include hc hi hl hu hχ in
theorem relativeChoice_agrees (v : AbsoluteValue F ℝ) {L : ℂ} (hL : L ^ 2 = normWeight d (-1))
    (t : Fˣ) (z : Torus d) (δ : SL(2, F)) :
    SL2.Agrees (relativeChoice C) v L t z δ :=
  (((sl2Transfer _ χ s hl hχ (relativeChoice_isChoice C hc hi hl hu) (SL2.cocycleLaw _)
    (relativeChoice_baseChange C hc hi hl hu)).2 v L hL t).2 z δ).2

variable {K : Type} [Field K] [Algebra F K] [IsSepClosure F K]
  (τ : Extension d →ₐ[F] K) (v : AbsoluteValue F ℝ) (t : Fˣ)

include hc hi hl hu hχ τ in
theorem relativeChoice_deltaZero (z : Torus d) (δ : SL(2, F)) :
    SL2.deltaZero (relativeChoice C) v t z δ = tateDeltaZero K hl v t z δ :=
  (tateDeltaZero_ls τ hl v t hχ (relativeChoice_isChoice C hc hi hl hu) (SL2.cocycleLaw _)
    (relativeChoice_baseChange C hc hi hl hu) z δ).symm

include hc hi hl hu hχ τ in
theorem transfers_iff_relativeChoice [TopologicalSpace F] {b : Fˣ} (f : SL(2, F) → ℂ) {L : ℂ}
    (m : RegularMeasures d b) (hL : L ^ 2 = normWeight d (-1)) (g : Torus d → ℂ) :
    Transfers f v L t m g ↔ ∀ z : Torus d, ∀ hz : z.val.val.im ≠ 0,
      g z = orbitSum (m z hz) f (fun δ => L⁻¹ * SL2.deltaZero (relativeChoice C) v t z δ) :=
  transfers_iff_ls τ hl v t hχ (relativeChoice_isChoice C hc hi hl hu) (SL2.cocycleLaw _)
    (relativeChoice_baseChange C hc hi hl hu) f L m hL g

end Langlands.Endoscopy.Cover.EndoscopicSL2
