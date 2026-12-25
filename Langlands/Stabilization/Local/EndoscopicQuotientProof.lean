import Langlands.Stabilization.Local.EndoscopicQuotient

/-! # Descent to the transfer range and propagation of compact support -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.Weighted
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm

universe u v w x y z m n s t p
variable {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {ι : Type x} [Fintype ι] (E : ι → WeightedTransfer A W)
  (U : ∀ i, Submodule ℂ (Dist (E i).target)) (I : ∀ i, Dist (E i).target →ₗ[ℂ] Dist B)

theorem family_apply (d : ∀ i, U i) : weightedFamilySum E U I d = ∑ i, I i (d i) := by
  simp only [weightedFamilySum, LinearMap.sum_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.proj_apply]

theorem presentation (laws : WeightedQuotientLaws.{u,v,w,x,y,z}) :
    PresentationStatement.{u,v,w,x,y,z,t} := by
  intro A B W _ _ ι _ E U I N κ R hker hn L _ d Q descent perm
  let J (r : κ) := ∑ l, d r l • Q r l
  have eq (r) (δ) : J r δ = ∑ l, d r l • Q r l δ := by
    simp only [J, LinearMap.sum_apply, LinearMap.smul_apply]
  have inv (r) (a) (ha : a ∈ (R r).automorphisms) (δ) : J r (a δ) = J r δ := by
    obtain ⟨e,he⟩ := perm r a ha
    rw [eq, eq]
    exact Fintype.sum_equiv e _ _ (fun l => he l δ)
  have ev := (laws A B W ι E U N κ R hker I J hn
    (fun r j δ => (descent r j δ).trans (eq r δ).symm) inv).2.1
  have hc : Computes E U I (endoscopicIntegral E U I) := by
    intro b f
    rw [ev, family_apply, LinearMap.sum_apply]
  refine ⟨hc,fun b b' h f => ?_⟩
  rw [← hc b f, ← hc b' f, h]

private theorem family_single (i : ι) (δ : U i) :
    weightedFamilySum E U I (Pi.single i δ) = I i δ := by
  rw [family_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem singleTransfer : SingleTransferStatement.{u,v,w,x} := by
  intro A B W _ _ ι _ E U I G hc f ψ
  constructor
  · intro h i δ hδ
    let b : ∀ j, U j := Pi.single i ⟨δ,hδ⟩
    have ht : leviTransferSum E U b = (E i).transfer.dualMap δ :=
      family_single E U _ i ⟨δ,hδ⟩
    have hs : weightedFamilySum E U I b = I i δ := family_single E U I i ⟨δ,hδ⟩
    have eq := h _ ⟨b,rfl⟩
    rw [hc, ht] at eq
    rw [← hs, family_apply, LinearMap.sum_apply]
    exact eq
  rintro h γ ⟨b,rfl⟩
  rw [hc, leviTransferSum, family_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i _ (b i).property

theorem supportTransfer : SupportTransferStatement.{u,v,w,x,m,n,s,t,p} := by
  intro A B W _ _ ι _ E U I G hc M X _ _ _ H Y _ _ _ Γ γ supp stable rel lift proper hs f
  choose K hK hv using fun i => hs i f
  choose Ω hΩ cover using fun i => proper i (K i) (hK i)
  refine ⟨⋃ i, Ω i, isCompact_iUnion hΩ, fun g hg => ?_⟩
  obtain ⟨b,hb,matching⟩ := lift g
  change G (γ g) f = 0
  rw [← hb, hc]
  apply Finset.sum_eq_zero
  intro i _
  apply hv i (b i)
  apply Set.disjoint_left.mpr
  intro y hy hsat
  obtain ⟨x,hx,hrel⟩ := matching i y hy
  obtain ⟨m,z,hz,he⟩ := cover i y hsat x hrel
  exact Set.disjoint_left.mp hg hx ⟨m,z,Set.mem_iUnion.mpr ⟨i,hz⟩,he⟩

theorem endoscopicQuotient : EndoscopicQuotientStatement.{u,v,w,x,y,z,m,n,s,t,p} :=
  ⟨presentation,singleTransfer,supportTransfer⟩

end Langlands.Stabilization.Local.Weighted
