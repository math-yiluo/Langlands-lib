import Langlands.Representation.RealReductive.VoganBlockComparison

/-! # Comparing decompositions by vectors shared between summands -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z i j
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {X : ModuleRep.{u,v,w} P} {Y : ModuleRep.{u,v,z} P}
namespace Biproduct
variable {ι : Type i} [Fintype ι] {κ : Type j} [Fintype κ]
  {F : ι → ModuleRep.{u,v,w} P} {H : κ → ModuleRep.{u,v,z} P}

/-- Each summand on the right shares a nonzero vector with a chosen summand on the left. -/
structure SharedBlocks (B : Biproduct X F) (C : Biproduct Y H) (e : X.Space ≃ₗ[ℂ] Y.Space) where
  index : κ → ι
  shared : ∀ b, ∃ x : (F (index b)).Space, x ≠ 0 ∧
    C.j b (C.p b (e (B.j (index b) x))) = e (B.j (index b) x)

namespace SharedBlocks
variable {B : Biproduct X F} {C : Biproduct Y H} {e : X.Space ≃ₗ[ℂ] Y.Space}
  (S : SharedBlocks B C e) (he : X.Intertwines Y e.toLinearMap)
  (hs : ∀ a, (F a).HasInvertibleStabilizers)

include he hs in
theorem roundTrip (b : κ) : Function.Bijective (fun x =>
    B.p (S.index b) (e.symm (C.j b (C.p b (e (B.j (S.index b) x)))))) := by
  obtain ⟨x,hx,h⟩ := S.shared b
  exact hs _ _ ((B.hp _).comp_map (he.inv.comp_map ((C.hj b).comp_map
    ((C.hp b).comp_map (he.comp_map (B.hj _)))))) x hx (by
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,h,e.symm_apply_apply,B.projection_inclusion])

include he hs in
theorem injective : Function.Injective S.index := by
  intro b c h
  by_contra hbc
  obtain ⟨x,hx,hx'⟩ := S.shared c
  have hi := (S.roundTrip he hs b).1
  rw [h] at hi
  have hz : C.p b (e (B.j (S.index c) x)) = 0 :=
    (congrArg (C.p b) hx'.symm).trans (C.projection_other hbc _)
  exact hx (hi (by simp only [hz,map_zero]))

include he hs in
theorem bijective (hc : Fintype.card ι ≤ Fintype.card κ) : Function.Bijective S.index := by
  have hi := S.injective he hs
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨hi,le_antisymm (Fintype.card_le_of_injective _ hi) hc⟩

/-- Project each right summand onto the left summand specified by its shared vector. -/
def diagonal : Module.End ℂ X.Space :=
  ∑ b, (B.j (S.index b)).comp ((B.p (S.index b)).comp (e.symm.toLinearMap.comp
    ((C.j b).comp ((C.p b).comp e.toLinearMap))))

include he in
theorem diagonal_intertwines : X.Intertwines X S.diagonal := by
  have ht (b : κ) := (B.hj (S.index b)).comp_map ((B.hp (S.index b)).comp_map
    (he.inv.comp_map ((C.hj b).comp_map ((C.hp b).comp_map he))))
  constructor
  · intro k x
    simp only [diagonal,LinearMap.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun b _ => (ht b).1 k x
  · intro a x
    simp only [diagonal,LinearMap.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun b _ => (ht b).2 a x

theorem diagonal_apply (b : κ) (y : (H b).Space) :
    S.diagonal (e.symm (C.j b y)) = B.j (S.index b) (B.p (S.index b) (e.symm (C.j b y))) := by
  classical
  simp only [diagonal,LinearMap.sum_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    e.apply_symm_apply]
  rw [Finset.sum_eq_single b]
  · rw [C.projection_inclusion]
  · intro c _ hcb
    rw [C.projection_other hcb]
    simp only [map_zero]
  · simp

include he hs in
theorem diagonal_injective (hc : Fintype.card ι ≤ Fintype.card κ) :
    Function.Injective S.diagonal := by
  apply B.injective_of_fixed_vectors hs (S.diagonal_intertwines he)
  intro a
  obtain ⟨b,rfl⟩ := (S.bijective he hs hc).2 a
  obtain ⟨x,hx,h⟩ := S.shared b
  refine ⟨x,hx,?_⟩
  have hd := S.diagonal_apply b (C.p b (e (B.j (S.index b) x)))
  rwa [h,e.symm_apply_apply,B.projection_inclusion] at hd

include he hs in
theorem equivalent (hc : Fintype.card ι ≤ Fintype.card κ) (b : κ) :
    (H b).IsEquivalent (F (S.index b)) := by
  let f := (B.p (S.index b)).comp (e.symm.toLinearMap.comp (C.j b))
  have hf : (H b).Intertwines (F (S.index b)) f :=
    (B.hp _).comp_map (he.inv.comp_map (C.hj b))
  have hi : Function.Injective f := by
    intro y z hyz
    have h : e.symm (C.j b y) = e.symm (C.j b z) := by
      apply S.diagonal_injective he hs hc
      rw [S.diagonal_apply,S.diagonal_apply]
      exact congrArg (B.j _) hyz
    simpa only [C.projection_inclusion] using congrArg (C.p b) (e.symm.injective h)
  have ho : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := (S.roundTrip he hs b).2 x
    exact ⟨C.p b (e (B.j (S.index b) y)),hy⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,ho⟩,hf⟩

end SharedBlocks
end Biproduct
end Langlands.Archimedean.HarishChandraPair.ModuleRep
