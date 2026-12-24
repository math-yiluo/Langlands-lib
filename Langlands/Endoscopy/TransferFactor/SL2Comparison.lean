import Langlands.Endoscopy.TransferFactor.SL2Cocycle
import Langlands.Endoscopy.TransferFactor.SL2Proof
import Langlands.Endoscopy.TransferFactor.SplittingChangeReduction
import Langlands.Endoscopy.TransferFactor.ChiChoiceChangeProof
import Langlands.Endoscopy.TransferFactor.WeilCoherencePinnedProof

/-! # Uniqueness of the comparison class for elliptic SL₂ -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Langlands.Endoscopy.Data Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.EllipticSL2

namespace Langlands.Endoscopy.TransferFactor

/-- Rigidity for a reduced pairing with at most one simple root. If the simple lift
is missing, every word with a Tits representative is empty. -/
theorem IsDualSplitting.rigid_of_subsingleton {W : Type*} [Group W] {n : ℕ}
    {grp : Subgroup (ComplexGL n × W)} {ι : Type*} [Finite ι]
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} [P.IsReduced] {b : P.Base}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
    {s : W → ComplexGL n} (hs : IsDualSplitting grp P b j x s)
    (hr : Subsingleton b.support) : IsDualTitsRigid grp P b j x := by
  by_cases he : ∀ a ∈ b.support, ∃ m, IsDualSimpleTitsElement grp P j x a m
  · exact isDualTitsRigid_of_simpleLifts (DualTits.simpleLifts_of_subsingleton hs hr he)
      hs.injective
  have aux (ω : P.weylGroup) (m : ComplexGL n) (hm : IsDualTitsElement grp P b j x ω m) :
      m = 1 := by
    obtain ⟨l, ms, _, _, hl, hm⟩ := hm
    cases l with
    | nil => cases hl; exact hm
    | cons i l =>
      obtain ⟨m₀, _, h₀, _, _⟩ := List.forall₂_cons_left_iff.mp hl
      exfalso
      apply he
      intro a ha
      rw [hr.elim i ⟨a, ha⟩] at h₀
      exact ⟨m₀, h₀⟩
  exact fun _ _ _ _ h h' _ => (aux _ _ h).trans (aux _ _ h').symm

namespace SL2

variable {F : Type} [Field F] {d : F} [Fact (¬ IsSquare d)]
  {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (C : Choice d W)
  {χ : (Extension d)ˣ →* ℂˣ} {s : Fˣ} (hc : IsChoice C χ s)

/-- A comparison of the LS embeddings for the elliptic datum. -/
abbrev IsComparison (c : W → Dual) : Prop :=
  IsDeltaIIITwoCocycle (D C) C.P C.b C.PH C.bH C.ρ C.ρ C.q C.weilChi j C.x xH
    1 (sectionH C) c

include hc in
theorem IsChoice.reduced : C.P.IsReduced := by
  have hs (i : Bool) : C.P.root i = 2 ∨ C.P.root i = -2 := by
    have hi : C.P.root i ∈ pairingRootFinset C.P := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simpa only [hc.roots_eq, roots, Finset.mem_insert, Finset.mem_singleton] using hi
  apply C.P.isReduced_iff'.mpr
  intro i k h _
  have hn := C.P.root.injective.ne h
  have hi := hs i
  have hk := hs k
  omega

variable {c a : W → Dual}

include hc in
/-- The entire comparison function is well defined up to a single coboundary. -/
theorem comparison_class (h : IsComparison C c) (ha : IsComparison C a) :
    ∃ t, ∀ w, c w = a w * (dualAct C.q C.ρ w t * t⁻¹) := by
  obtain ⟨hs, _, hg, hh⟩ := (comparison_iff C c).mp h
  have hga := ((comparison_iff C a).mp ha).2.2.1
  let : C.P.IsReduced := IsChoice.reduced C hc
  obtain ⟨t, ht⟩ := chiEmbeddingConjugacy ChiChoiceChange.chiChoiceChange _ C.P C.b C.ρ C.ρ
    C.q C.weilChi j C.x 1 (rankOne_galois C.ρ C.P) hs
    (hs.rigid_of_subsingleton hc.rank_one) _ _ hga hg
  refine ⟨t, fun w => hs.injective ?_⟩
  have hw := ht w
  unfold ambientPart at hw
  have he : sectionH C w * j t * (sectionH C w)⁻¹ = j (dualAct C.q C.ρ w t) :=
    IsChiEmbedding.conj_torus C.q C.ρ C.ρ hh w t
  calc j (c w) = sectionH C w * ((j (c w))⁻¹ * sectionH C w)⁻¹ := by group
    _ = j (a w * (dualAct C.q C.ρ w t * t⁻¹)) := by
      rw [hw, mul_left_comm (a w), map_mul, map_mul, map_inv j t, ← he]
      group

include hc in
/-- Every particular comparison determines the full character on the norm-one torus. -/
theorem hasValue_iff_pair (h : IsComparison C c) (z : Torus d) (v : ℂˣ) :
    HasValue C z v ↔ v = C.pair c z := by
  obtain ⟨_, hG, hH, hs, hp, -⟩ := hc.exists_value
  constructor
  · rintro ⟨_, _, _, _, a, ha, rfl⟩
    obtain ⟨t, ht⟩ := comparison_class C hc ha h
    have he : a = c * fun w => dualAct C.q C.ρ w t * t⁻¹ := funext ht
    erw [he, hp.map_mul _ _ (cocycleLaw C c h) (isDualCocycle_coboundary C.q C.ρ t),
      hp.coboundary t, mul_one]
  · exact fun hv => ⟨hG, hH, hs, hp, c, h, hv⟩

include hc in
theorem hasValue_unique (z : Torus d) : ∃! v, HasValue C z v := by
  obtain ⟨_, _, _, _, _, a, ha, _⟩ := hc.exists_value
  exact ⟨_, (hasValue_iff_pair C hc ha z _).mpr rfl,
    fun v => (hasValue_iff_pair C hc ha z v).mp⟩

end SL2

open SL2 in
theorem SL2.pair_eq_inverseRestriction {F : Type} [Field F] [CharZero F]
    {d : F} [Fact (¬ IsSquare d)] {W : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (C : Choice d W) {χ : (Extension d)ˣ →* ℂˣ} {s : Fˣ}
    (hl : LocalClasses d) (hχ : IsChi d χ) (hc : IsChoice C χ s) (hb : BaseChange C)
    {c : W → Dual} (h : IsComparison C c) : C.pair c = inverseRestriction χ := by
  apply MonoidHom.ext
  intro z
  have hv := ((sl2Transfer C χ s hl hχ hc (cocycleLaw C) hb).1 z).1
  exact ((hasValue_iff_pair C hc h z _).mp hv).symm

end Langlands.Endoscopy.TransferFactor
