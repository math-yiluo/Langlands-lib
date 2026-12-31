import Langlands.LinearAlgebra.SubmoduleFinrank
import Langlands.Representation.RealReductive.CartanDimension
import Langlands.Representation.RealReductive.CartanRootFrameProof
import Langlands.Representation.RealReductive.CartanRootSpaceDimension
import Langlands.Representation.RealReductive.CartanPositiveSystemExists

/-! # Counting vanishing roots on different Cartans through an element -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Langlands.RealReductive TensorProduct
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
open private isCartanRoot_neg from Langlands.Representation.RealReductive.CartanPositiveSystemExists
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h t : LieSubalgebra ℝ R.lieAlgebra} {n : ℕ}
set_option maxHeartbeats 1500000

/-- All roots vanishing at the given Cartan element, with both signs. -/
def singularCartanRoots (hh : R.IsCartanSubalgebra h) (X : h) : Finset (h →ₗ[ℝ] ℂ) :=
  (finite_cartanRoots hh).toFinset.filter fun α => α X = 0

@[simp] theorem mem_singularCartanRoots (hh : R.IsCartanSubalgebra h) (X : h) (α : h →ₗ[ℝ] ℂ) :
    α ∈ singularCartanRoots hh X ↔ R.IsCartanRoot h α ∧ α X = 0 := by
  simp [singularCartanRoots]

/-- The complex centralizer dimension counts the zero weight with multiplicity
`rank` and every vanishing root with multiplicity one. -/
theorem finrank_ker_ad_eq_rank_add_card (hh : R.IsThetaStableCartan h) (X : h) :
    Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ R.complexLieAlgebra
      ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)))) =
        LieAlgebra.rank ℝ R.lieAlgebra + (singularCartanRoots hh.1 X).card := by
  let x : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)
  let D := LieAlgebra.ad ℂ R.complexLieAlgebra x
  let s := singularCartanRoots hh.1 X
  have he : LinearMap.ker D = ⨆ α ∈ insert 0 s, R.cartanRootSpace h α := by
    apply le_antisymm
    · intro y hy
      have hxy : ⁅x, y⁆ = 0 := LinearMap.mem_ker.mp hy
      obtain ⟨B⟩ := cartanRootFrame R h hh
      have hb (i) : ⁅x, B.b i⁆ = B.root i X • B.b i := (R.mem_cartanRootSpace h).mp (B.mem i) X
      have hz := congrArg (LieAlgebra.ad ℂ R.complexLieAlgebra x) (B.b.sum_repr y)
      simp only [map_sum, map_smul, LieAlgebra.ad_apply, hb, hxy, smul_smul] at hz
      have hcoeff := Fintype.linearIndependent_iff.mp B.b.linearIndependent _ hz
      rw [← B.b.sum_repr y]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : B.b.repr y i = 0
      · simp [hi]
      have hm : B.root i ∈ insert 0 s := by
        rw [Finset.mem_insert]
        by_cases h0 : B.root i = 0
        · exact Or.inl h0
        exact Or.inr ((mem_singularCartanRoots hh.1 X _).mpr
          ⟨⟨h0,fun e => B.b.ne_zero i (by simpa [e] using B.mem i)⟩,
            (mul_eq_zero.mp (hcoeff i)).resolve_left hi⟩)
      exact Submodule.smul_mem _ _ ((le_biSup (fun α => R.cartanRootSpace h α) hm) (B.mem i))
    · refine iSup₂_le fun α ha z hz => ?_
      have hα : α X = 0 := by
        rcases Finset.mem_insert.mp ha with rfl | hα
        · rfl
        exact ((mem_singularCartanRoots hh.1 X α).mp hα).2
      change ⁅x,z⁆ = 0
      exact ((R.mem_cartanRootSpace h).mp hz X).trans (by rw [hα,zero_smul])
  have h0 : 0 ∉ s := fun h0 => ((mem_singularCartanRoots hh.1 X 0).mp h0).1.1 rfl
  change Module.finrank ℂ (LinearMap.ker D) = _
  rw [he, Langlands.Plancherel.finrank_biSup_eq_sum (R.iSupIndep_cartanRootSpace hh.1),
    Finset.sum_insert h0, finrank_cartanRootSpace_zero hh.1, R.finrank_cartan_eq_rank hh.1]
  congr 1
  exact (Finset.sum_congr rfl fun α ha => R.finrank_cartanRootSpace_eq_one hh
    ((mem_singularCartanRoots hh.1 X α).mp ha).1).trans (by simp)

theorem card_singularCartanRoots_eq (hh : R.IsThetaStableCartan h) (ht : R.IsThetaStableCartan t)
    (X : h) (Y : t) (he : (X : R.lieAlgebra) = (Y : R.lieAlgebra)) :
    (singularCartanRoots hh.1 X).card = (singularCartanRoots ht.1 Y).card := by
  have hx := finrank_ker_ad_eq_rank_add_card hh X
  rw [he] at hx
  exact Nat.add_left_cancel (hx.symm.trans (finrank_ker_ad_eq_rank_add_card ht Y))

private def signedRoots (α : Fin n → h →ₗ[ℝ] ℂ) (p : Fin n × Bool) : h →ₗ[ℝ] ℂ :=
  if p.2 then α p.1 else -α p.1

/-- An upper bound by `n` pairs on one Cartan makes any `n` independent
pairs of vanishing roots on the other Cartan exhaustive. -/
theorem cover_singularCartanRoots_of_eq (hh : R.IsThetaStableCartan h) (ht : R.IsThetaStableCartan t)
    (X : h) (Y : t) (he : (X : R.lieAlgebra) = (Y : R.lieAlgebra))
    (α : Fin n → h →ₗ[ℝ] ℂ) (β : Fin n → t →ₗ[ℝ] ℂ)
    (hc : ∀ a, R.IsCartanRoot h a → a X = 0 → ∃ i, a = α i ∨ a = -α i)
    (hb : ∀ i, R.IsCartanRoot t (β i)) (hz : ∀ i, β i Y = 0)
    (hd : ∀ i, ∃ U : t, ∀ j, (β j U).im = if j = i then 2 else 0)
    (b : t →ₗ[ℝ] ℂ) (hr : R.IsCartanRoot t b) (hv : b Y = 0) : ∃ i, b = β i ∨ b = -β i := by
  have hle : singularCartanRoots hh.1 X ⊆ Finset.univ.image (signedRoots α) := by
    intro a ha
    obtain ⟨hra,hxa⟩ := (mem_singularCartanRoots hh.1 X a).mp ha
    obtain ⟨i,h | h⟩ := hc a hra hxa
    · exact Finset.mem_image.mpr ⟨(i,true),Finset.mem_univ _,h.symm⟩
    · exact Finset.mem_image.mpr ⟨(i,false),Finset.mem_univ _,h.symm⟩
  have hinj : Function.Injective (signedRoots β) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    obtain ⟨U,hU⟩ := hd i
    have hval := congrArg (fun a : t →ₗ[ℝ] ℂ => (a U).im) e
    by_cases hij : j = i
    · subst j
      cases u <;> cases v <;> first | rfl | norm_num [signedRoots,hU] at hval
    cases u <;> cases v <;> norm_num [signedRoots,hU,hij] at hval
  have hsub : Finset.univ.image (signedRoots β) ⊆ singularCartanRoots ht.1 Y := by
    intro a ha
    obtain ⟨⟨i,v⟩,_,rfl⟩ := Finset.mem_image.mp ha
    rw [mem_singularCartanRoots]
    cases v
    · exact ⟨isCartanRoot_neg ht (hb i),by simp [signedRoots,hz]⟩
    · exact ⟨hb i,hz i⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hinj, ← card_singularCartanRoots_eq hh ht X Y he]
    exact (Finset.card_le_card hle).trans Finset.card_image_le)
  have hm := (mem_singularCartanRoots ht.1 Y b).mpr ⟨hr,hv⟩
  rw [← heq] at hm
  obtain ⟨⟨i,v⟩,_,rfl⟩ := Finset.mem_image.mp hm
  exact ⟨i,by cases v <;> simp [signedRoots]⟩
end Langlands.RealReductive.RealReductiveGroup
