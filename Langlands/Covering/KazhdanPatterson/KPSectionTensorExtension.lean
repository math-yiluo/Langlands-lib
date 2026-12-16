import Langlands.Covering.KazhdanPatterson.KPSectionCornerTrace
import Langlands.Covering.KazhdanPatterson.KPTraceTensorInsertion
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection

/-! # Local variation in ordinary and covered restricted tensors -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace Langlands.KazhdanPatterson.KPArchRadial
open HarmonicAnalysis HarmonicAnalysis.Distribution Filter Set Function kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (inl)
open scoped RestrictedProduct
attribute [local instance] trivialCoefficientAction

variable {A : Type*} [Fintype A]

section Local
variable {B Y : Type*} [Group B] [TopologicalSpace B] [Group Y]

theorem IsSectionExtension.identity : IsSectionExtension Unit (MonoidHom.id B)
    (fun u : SchwartzBruhat B => (u : B → ℂ)) := by
  intro y
  refine ⟨fun _ => 1,fun _ => y,fun u s t => ?_⟩
  simp

theorem IsSectionExtension.projection [IsTopologicalGroup B] [Group A] (j : A →* B)
    (hj : ∀ a, j a ∈ Subgroup.center B) (ε : A →* ℂˣ) :
    IsSectionExtension A (MonoidHom.id B)
      (fun u : SchwartzBruhat B => (antiGenuineProjection j ε u : B → ℂ)) := by
  intro y
  refine ⟨fun a => (Fintype.card A : ℂ)⁻¹ * (ε a : ℂ),fun a => j a * y,fun u s t => ?_⟩
  dsimp only
  rw [antiGenuineProjection_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc,MonoidHom.id_apply,MonoidHom.id_apply,← mul_assoc,← mul_assoc,
    ← Subgroup.mem_center_iff.mp (hj a) s,mul_assoc s]
  simp only [mul_assoc]

theorem IsSectionExtension.pullback {G : Type*} [Group G] [TopologicalSpace G]
    {j : B →* Y} {k : SchwartzBruhat B → Y → ℂ} (h : IsSectionExtension A j k)
    (e : G ≃ₜ* B) : IsSectionExtension A (j.comp e.toMonoidHom)
      (fun u => k (Hecke.TestFunction.pullback e.symm.toHomeomorph u)) := by
  intro y
  obtain ⟨d,v,hv⟩ := h y
  refine ⟨d,fun i => e.symm (v i),fun u s t => ?_⟩
  dsimp only
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  change d i * u (e.symm (e s * v i * e t)) = _
  rw [map_mul,map_mul,e.symm_apply_apply,e.symm_apply_apply]

end Local

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ w, Group (G w)]
  {J : ∀ w, Subgroup (G w)} {Y : Type*} [Group Y] (i : ι)

theorem IsSectionExtension.of_product [TopologicalSpace (G i)]
    {p : SchwartzBruhat (G i) → G i → ℂ} (hp : IsSectionExtension A (MonoidHom.id (G i)) p)
    (q : (Πʳ w, [G w, J w]) →* Y) (hq : Surjective q) {b : ∀ w, G w → ℂ}
    (hb : ∀ᶠ w in cofinite, ∀ x ∈ J w, b w x = 1)
    (k : SchwartzBruhat (G i) → Y → ℂ)
    (hk : ∀ f z, k f (q z) = ∏ᶠ w, update b i (p f) w (z w)) :
    IsSectionExtension A (q.comp (RestrictedProduct.mulSingleMonoidHom J i)) k := by
  intro y
  obtain ⟨z,rfl⟩ := hq y
  obtain ⟨d,v,hv⟩ := hp (z i)
  let m := ∏ᶠ w ∈ univ \ {i}, b w (z w)
  refine ⟨fun a => d a * m,v,fun f s t => ?_⟩
  let x := RestrictedProduct.mulSingle J i s * z * RestrictedProduct.mulSingle J i t
  have hf : HasFiniteMulSupport (fun w => update b i (p f) w (x w)) := by
    apply eventually_cofinite.mp
    filter_upwards [hb,x.eventually,eventually_cofinite_ne i] with w hw hx hn
    rw [update_of_ne hn,hw _ hx]
  have ht : (∏ᶠ w ∈ univ \ {i}, update b i (p f) w (x w)) = m := by
    apply finprod_mem_congr rfl
    intro w hw
    have hn : w ≠ i := hw.2
    rw [update_of_ne hn]
    simp only [x,RestrictedProduct.mul_apply,RestrictedProduct.mulSingle_eq_of_ne _ _ hn,one_mul,mul_one]
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul,← map_mul,hk]
  change (∏ᶠ w, update b i (p f) w (x w)) = _
  rw [← finprod_mem_univ,← finprod_mem_mul_sdiff' (subset_univ {i})
    (hf.subset inter_subset_right),finprod_mem_singleton,ht,update_self]
  have he : x i = s * z i * t := by simp [x]
  rw [he,show p f (s * z i * t) = _ from hv f s t,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem IsSectionExtension.linearTensor [∀ w, TopologicalSpace (G w)] [TopologicalSpace Y]
    (q : (Πʳ w, [G w, J w]) ≃ₜ* Y) {b : ∀ w, G w → ℂ}
    (hb : ∀ᶠ w in cofinite, ∀ x ∈ J w, b w x = 1) :
    IsSectionExtension Unit (q.toMonoidHom.comp (RestrictedProduct.mulSingleMonoidHom J i))
      (fun f => kpTraceCentreCoordinates.linearTensor q (update b i (f : G i → ℂ))) :=
  IsSectionExtension.of_product i IsSectionExtension.identity q.toMonoidHom q.surjective hb _
    (fun _ => linearTensor_apply q _)

variable [CommGroup A] (D : RestrictedProductCocycleData J A) (ε : A →* ℂˣ)
local notation "L" => fun w => (D.localCocycle w).Extension
variable [TopologicalSpace (D.localCocycle i).Extension] [IsTopologicalGroup (D.localCocycle i).Extension]
  {u : ∀ w, (D.localCocycle w).Extension → ℂ}

/-- Project arbitrary local tests before extending them to the adelic cover. -/
def sectionCoverUpdate (u : ∀ w, (D.localCocycle w).Extension → ℂ)
    (f : SchwartzBruhat ((L) i)) : ∀ w, (D.localCocycle w).Extension → ℂ :=
  update u i (antiGenuineProjection (inl (D.localCocycle i)) ε f : (L) i → ℂ)

theorem sectionCoverUpdate_genuine (hu : D.IsGenuineLocalFactors ε⁻¹ u) (f : SchwartzBruhat ((L) i)) :
    D.IsGenuineLocalFactors ε⁻¹ (sectionCoverUpdate i D ε u f) := by
  constructor
  · intro w a g
    by_cases hw : w = i
    · subst w
      rw [sectionCoverUpdate,update_self]
      exact isAntiGenuine_antiGenuineProjection _ _ f a g
    rw [sectionCoverUpdate,update_of_ne hw,hu.genuine]
  filter_upwards [hu.eventually_eq_one,eventually_cofinite_ne i] with w hw hn
  rw [sectionCoverUpdate,update_of_ne hn]
  exact hw

theorem IsSectionExtension.coverTensor [Nonempty ι] (hu : D.IsGenuineLocalFactors ε⁻¹ u) :
    IsSectionExtension A (D.localEmbedding i)
      (fun f => D.restrictedTensor (sectionCoverUpdate i D ε u f)) :=
  IsSectionExtension.of_product (G := fun w => (D.localCocycle w).Extension) i
    (IsSectionExtension.projection (inl (D.localCocycle i)) (D.localCocycle i).inl_mem_center ε)
    D.coverMap D.coverMap_surjective hu.eventually_eq_one _
    (fun f => (sectionCoverUpdate_genuine i D ε hu f).restrictedTensor_coverMap)

end Langlands.KazhdanPatterson.KPArchRadial
