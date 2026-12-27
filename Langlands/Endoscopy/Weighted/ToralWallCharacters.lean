import Langlands.Endoscopy.Weighted.ToralMonodromyCharacters

/-! # Reflection relations on integral cocharacters and their characters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ToralMonodromy
open Nonstandard CentralProjection Multiplicative Representation

variable {D : BasedDatum} (i : D.I) (κ : DualTorus D)

/-- The root pairs evenly with the whole cocharacter lattice. -/
def EvenRoot : Prop := ∀ y : D.Y, Even (D.datum.root' i y)

/-- Invariance imposes exactly the powers prescribed by pairings against the root. -/
theorem reflection_fixed_iff_powers :
    dualAction D (RootPairing.Equiv.reflection D.datum i) κ = κ ↔
      ∀ y : D.Y, κ (ofAdd (D.datum.coroot i)) ^ (D.datum.root' i y) = 1 := by
  have h (y : D.Y) : dualAction D (RootPairing.Equiv.reflection D.datum i) κ (ofAdd y) =
      κ (ofAdd y) ↔ κ (ofAdd (D.datum.coroot i)) ^ (D.datum.root' i y) = 1 := by
    change κ (ofAdd (D.datum.coreflection i y)) = κ (ofAdd y) ↔ _
    rw [RootPairing.coreflection_apply, ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, div_eq_self]
  exact ⟨fun he y => (h y).mp (DFunLike.congr_fun he _),
    fun he => MonoidHom.ext fun z => (h z.toAdd).mpr (he _)⟩

/-- The only extra value is the sign on a coroot whose root pairs evenly. -/
theorem reflection_fixed_iff :
    dualAction D (RootPairing.Equiv.reflection D.datum i) κ = κ ↔
      κ (ofAdd (D.datum.coroot i)) = 1 ∨
      EvenRoot i ∧ κ (ofAdd (D.datum.coroot i)) = -1 := by
  rw [reflection_fixed_iff_powers]
  let a := κ (ofAdd (D.datum.coroot i))
  constructor
  · intro h
    have h2 : (a : ℂ) ^ 2 = 1 := by
      have ht := h (D.datum.coroot i)
      rw [show D.datum.root' i (D.datum.coroot i) = 2 from D.datum.root_coroot_two i,
        zpow_two] at ht
      rw [sq]
      exact congrArg Units.val ht
    rcases sq_eq_one_iff.mp h2 with h1 | hn
    · exact Or.inl (Units.ext h1)
    · refine Or.inr ⟨fun y => ?_, Units.ext hn⟩
      have he : (a : ℂ) ^ (D.datum.root' i y) = 1 := by
        rw [← Units.val_zpow_eq_zpow_val]
        exact congrArg Units.val (h y)
      rw [hn, neg_one_zpow_eq_ite] at he
      split at he
      · assumption
      · norm_num at he
  · rintro (h | ⟨he, hn⟩) y
    · rw [h, one_zpow]
    · rw [hn]
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val]
      exact (he y).neg_one_zpow

/-- The parity character of an integral linear form. -/
def parityCharacter (f : D.Y →ₗ[ℤ] ℤ) : DualTorus D where
  toFun z := (-1 : ℂˣ) ^ f z.toAdd
  map_one' := by rw [toAdd_one, map_zero, zpow_zero]
  map_mul' _ _ := by rw [toAdd_mul, map_add, zpow_add]

theorem exists_sign_iff :
    (∃ η : DualTorus D, dualAction D (RootPairing.Equiv.reflection D.datum i) η = η ∧
      η (ofAdd (D.datum.coroot i)) = -1) ↔ EvenRoot i := by
  constructor
  · rintro ⟨η, h, hn⟩
    rcases (reflection_fixed_iff i η).mp h with h1 | h'
    · have e : (1 : ℂ) = -1 := congrArg Units.val (h1.symm.trans hn)
      norm_num at e
    · exact h'.1
  · intro he
    have he' : ∀ y, ∃ a : ℤ, D.datum.root' i y = a + a := he
    choose f hf using he'
    let l : D.Y →+ ℤ := {
      toFun := f
      map_zero' := by have h := hf 0; rw [map_zero] at h; omega
      map_add' := by
        intro x y
        have h := hf (x + y)
        rw [map_add, hf x, hf y] at h
        omega }
    have hl : l (D.datum.coroot i) = 1 := by
      change f _ = 1
      have h := hf (D.datum.coroot i)
      rw [show D.datum.root' i (D.datum.coroot i) = 2 from D.datum.root_coroot_two i] at h
      omega
    have hv : parityCharacter l.toIntLinearMap (ofAdd (D.datum.coroot i)) = -1 := by
      change (-1 : ℂˣ) ^ l (D.datum.coroot i) = -1
      rw [hl, zpow_one]
    exact ⟨_, (reflection_fixed_iff i _).mpr (.inr ⟨he, hv⟩), hv⟩

variable {G : Type*} [Group G] (m : G →* D.datum.Aut)
    (hr : RootPairing.Equiv.reflection D.datum i ∈ m.range)

include hr in
theorem project_coroot_relation (y : D.Y) :
    (D.datum.root' i y) • project m (D.datum.coroot i) = 0 := by
  obtain ⟨g, hg⟩ := hr
  have h := Coinvariants.mk_self_apply (LocalDuality.cocharacterAction m) g ((m g).coweightEquiv y)
  change project m ((m g).coweightEquiv.symm ((m g).coweightEquiv y)) =
    project m ((m g).coweightEquiv y) at h
  rw [LinearEquiv.symm_apply_apply, hg] at h
  change project m y = project m (D.datum.coreflection i y) at h
  rw [RootPairing.coreflection_apply, map_sub, map_zsmul] at h
  exact sub_eq_self.mp h.symm

include hr in
theorem two_project_coroot : (2 : ℤ) • project m (D.datum.coroot i) = 0 := by
  simpa only [show D.datum.root' i (D.datum.coroot i) = 2 from D.datum.root_coroot_two i]
    using project_coroot_relation i m hr (D.datum.coroot i)

include hr in
theorem project_coroot_zero (ho : ¬EvenRoot i) : project m (D.datum.coroot i) = 0 := by
  obtain ⟨y, hy⟩ := not_forall.mp ho
  obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hy
  have h := project_coroot_relation i m hr y
  rw [hk, add_smul, mul_comm (2 : ℤ), mul_smul, two_project_coroot i m hr, smul_zero,
    zero_add, one_smul] at h
  exact h

/-- For the reflection alone the exceptional sign occurs precisely when the coroot
survives in the coinvariants. -/
theorem project_coroot_ne_zero_iff (hm : m.range = Subgroup.zpowers (RootPairing.Equiv.reflection D.datum i)) :
    project m (D.datum.coroot i) ≠ 0 ↔ EvenRoot i := by
  constructor
  · exact fun hn => Classical.byContradiction fun h => hn (project_coroot_zero i m
      (by rw [hm]; exact Subgroup.mem_zpowers _) h)
  · intro he hz
    obtain ⟨η, hη, hs⟩ := (exists_sign_iff i).mpr he
    have hf : η ∈ (originalSystem D m).fixed := by
      rw [mem_fixed_iff_range, hm, Subgroup.zpowers_le]
      exact hη
    have h := characterEquiv_symm_apply m ⟨η, hf⟩ (D.datum.coroot i)
    rw [hz, ofAdd_zero, map_one] at h
    have e : (1 : ℂ) = -1 := congrArg Units.val (h.trans hs)
    norm_num at e

end Langlands.Endoscopy.Weighted.ToralMonodromy
