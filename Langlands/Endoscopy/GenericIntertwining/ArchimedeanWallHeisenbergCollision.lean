import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergFibre

/-! # Distinct positive weights on one unitary ray -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open ClassicalTits ClassicalWeight ClassicalAdjoint ArchimedeanClassical LiftScalar Langlands.RealReductive
open scoped Pointwise Classical
open private off_center from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergFibre

variable {n : ℕ} {L : Levi .linear n} (ht : Twist.unitary.Fits L)
  (hl : Function.Injective L.level) {β γ : Weight n}

local notation "ω" => fun a => restrict L (axis a)

include ht in
/-- Represent a positive weight by an ordered pair with nonfixed first endpoint. -/
theorem unitary_difference (hβ : β ∈ positiveWeights L) :
    ∃ a b : Fin n, a < b ∧ a ≠ a.rev ∧ β = ω a - ω b := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hβ).2
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hr
  have hab : a < b := (Finset.mem_filter.mp hp).2
  rw [map_sub]
  by_cases ha : a = a.rev
  · have hba : b.rev < a := Fin.rev_lt_iff.mpr (by rwa [← ha])
    have hb : b.rev ≠ b := by intro he; rw [he] at hba; exact hab.not_ge hba.le
    refine ⟨b.rev, a.rev, Fin.rev_lt_rev.mpr hab, by rw [Fin.rev_rev]; exact hb, ?_⟩
    rw [reversed_axis ht, reversed_axis ht, neg_sub_neg]
  · exact ⟨a, b, hab, ha, rfl⟩

variable {𝔸 G : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {S : ParabolicPair R}
  {H : Lattice n → S.splitPart} (J : ReadsRoots L H) (hL : L.Standard)
  (e : S.regularElement = H L.level)

local notation "ray" => fun δ => S.rootRay (J.root δ)
local notation "deg" δ:max => (PNat.val (levelDegree L δ) : ℝ)

include hL e in
private theorem degree_injective (hβ : β ∈ positiveWeights L) (hγ : γ ∈ positiveWeights L)
    (he : ray β = ray γ) (hd : deg β = deg γ) : β = γ := by
  funext y
  by_cases hy : y ∈ L.splitCenter
  · have hb := J.levelDegree_ray hL e (Finset.mem_union_left _ hβ) hy
    have hg := J.levelDegree_ray hL e (Finset.mem_union_left _ hγ) hy
    change deg β * ray β (H y) = (β y : ℝ) at hb
    rw [he, hd] at hb
    exact_mod_cast hb.symm.trans hg
  · rw [off_center hβ hy, off_center hγ hy]

include ht hl hL e in
private theorem larger_degree (hβ : β ∈ positiveWeights L) (hγ : γ ∈ positiveWeights L)
    (he : ray β = ray γ) (hd : deg β < deg γ) :
    ∃ i j : Fin n, i < j ∧ j.rev = j ∧ β = ω i ∧ γ = ω i + ω i := by
  obtain ⟨a,b,hab,ha,hb⟩ := unitary_difference ht hβ
  obtain ⟨c,d,_,_,hc⟩ := unitary_difference ht hγ
  let y := axis a - axis a.rev
  have hy : y ∈ L.splitCenter := test_mem ht hl a
  have hp : 0 < β y := by
    rw [hb, Pi.sub_apply, test_axis ht hl ha, test_axis ht hl ha,
      ite_eq_left rfl, ite_eq_right hab.ne']
    split <;> omega
  have h₁ : deg β * ray β (H y) = (β y : ℝ) :=
    J.levelDegree_ray hL e (Finset.mem_union_left _ hβ) hy
  have h₂ : deg γ * ray γ (H y) = (γ y : ℝ) :=
    J.levelDegree_ray hL e (Finset.mem_union_left _ hγ) hy
  rw [he] at h₁
  have hv : 0 < ray γ (H y) :=
    pos_of_mul_pos_right (by rw [h₁]; exact_mod_cast hp) (Nat.cast_nonneg _)
  have hlt : β y < γ y := by
    have hu := mul_lt_mul_of_pos_right hd hv
    rw [h₁, h₂] at hu
    exact_mod_cast hu
  have hc' : c = a ∧ d = a.rev ∧ γ y = 2 ∧ β y = 1 := by
    have hz := congrFun hc y
    rw [Pi.sub_apply, test_axis ht hl ha, test_axis ht hl ha] at hz
    split_ifs at hz <;> omega
  obtain ⟨hec, hed, htwo, hone⟩ := hc'
  subst c d
  rw [reversed_axis ht, sub_neg_eq_add] at hc
  have hdeg : deg γ = 2 * deg β := by
    apply mul_right_cancel₀ hv.ne'
    rw [mul_assoc, h₁, h₂, htwo, hone]
    norm_num
  have haxis : β = ω a := by
    funext x
    by_cases hx : x ∈ L.splitCenter
    · have h₃ : deg β * ray β (H x) = (β x : ℝ) :=
        J.levelDegree_ray hL e (Finset.mem_union_left _ hβ) hx
      have h₄ : deg γ * ray γ (H x) = (γ x : ℝ) :=
        J.levelDegree_ray hL e (Finset.mem_union_left _ hγ) hx
      rw [he] at h₃
      rw [hdeg, mul_assoc, h₃, hc, Pi.add_apply, Int.cast_add] at h₄
      exact_mod_cast (show (β x : ℝ) = (ω a x : ℝ) from by linarith)
    · rw [off_center hβ hx]
      simp [restrict, hx]
  have hb0 : ω b = 0 := sub_eq_self.mp (hb.symm.trans haxis)
  have hfix : b.rev = b := by
    by_contra hn
    have htst := test_axis ht hl (Ne.symm hn) b
    simp [hb0] at htst
  exact ⟨a,b,hab,hfix,haxis,hc⟩

/-- An axis with a reversal-fixed middle coordinate, carrying the short and doubled weights. -/
def ShortAxis (L : Levi .linear n) (β : Weight n) : Prop :=
  ∃ i j : Fin n, i < j ∧ j.rev = j ∧ β = restrict L (axis i)

include ht hl hL e in
theorem unitary_ray_cases (hβ : β ∈ positiveWeights L) (hγ : γ ∈ positiveWeights L)
    (he : ray β = ray γ) :
    β = γ ∨ (ShortAxis L β ∧ γ = β + β) ∨ (ShortAxis L γ ∧ β = γ + γ) := by
  rcases lt_trichotomy (deg β) (deg γ) with h | h | h
  · obtain ⟨i,j,hij,hj,hb,hg⟩ := larger_degree ht hl J hL e hβ hγ he h
    exact .inr (.inl ⟨⟨i,j,hij,hj,hb⟩, by rw [hb,hg]⟩)
  · exact .inl (degree_injective J hL e hβ hγ he h)
  · obtain ⟨i,j,hij,hj,hg,hb⟩ := larger_degree ht hl J hL e hγ hβ he.symm h
    exact .inr (.inr ⟨⟨i,j,hij,hj,hg⟩, by rw [hg,hb]⟩)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
