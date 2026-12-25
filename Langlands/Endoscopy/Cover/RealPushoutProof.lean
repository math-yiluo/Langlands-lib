import Langlands.Endoscopy.Cover.RealPushout
import Langlands.Endoscopy.Cover.CompactPushoutProof

/-! # Recognizing the real comparison as a topological pushout -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s

/-- The old kernel may be noncompact. The graph of the kernel map is still
closed and the projection of the new extension is proper. -/
theorem pushoutOfCompactTarget {K A G B E : Type*}
    [CommGroup K] [Group A] [Group G] [CommGroup B] [Group E]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace G]
    [TopologicalSpace B] [TopologicalSpace E]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup E]
    [T2Space A] [T2Space G] [T2Space B] [T2Space E] [CompactSpace B]
    (D : GroupExtension K A G) (hc : D.inl.range ≤ Subgroup.center A)
    (S : GroupExtension B E G) (hS : S.inl.range ≤ Subgroup.center E)
    (h : TopologicalGroup.IsSES D.inl D.rightHom) (he : TopologicalGroup.IsSES S.inl S.rightHom)
    (p : K →ₜ* B) (z : A →ₜ* E) (hk : ∀ k, z (D.inl k) = S.inl (p k))
    (hz : ∀ a, S.rightHom (z a) = D.rightHom a) : IsKernelPushout D hc p S z.toMonoidHom := by
  let N := centralPushoutRelation D hc (kernelToCenter p)
  let R := changeKernel D hc p
  have hclosed : IsClosed (N : Set (B × A)) := by
    change IsClosed (Set.range ((Prod.map (id : B → B) D.inl) ∘ fun k : K => ((p k)⁻¹,k)))
    rw [Set.range_comp]
    apply (Topology.IsClosedEmbedding.id.prodMap h.isClosedEmbedding).isClosedMap
    have eq : Set.range (fun k : K => ((p k)⁻¹,k)) = {x : B × K | x.1 = (p x.2)⁻¹} := by
      ext x
      exact ⟨by rintro ⟨k,rfl⟩; rfl, fun hx => ⟨x.2, Prod.ext (Eq.symm hx) rfl⟩⟩
    rw [eq]
    exact isClosed_eq continuous_fst (p.continuous.comp continuous_snd).inv
  have : T2Space (CentralPushout D hc (kernelToCenter p)) := inferInstance
  have hq := QuotientGroup.isOpenQuotientMap_mk (N := N)
  have hi : Continuous R.inl := hq.continuous.comp (continuous_id.prodMk continuous_const)
  have hr : TopologicalGroup.IsSES R.inl R.rightHom :=
    ⟨hi.isClosedEmbedding R.inl_injective,
      hq.of_comp_iff.mp (h.isOpenQuotientMap.comp isOpenQuotientMap_snd),
      MonoidHom.mulExact_iff.mpr R.range_inl_eq_ker_rightHom.symm⟩
  have hcomm : ∀ b a, Commute (S.inl b) (z.toMonoidHom a) := fun b a =>
    (Subgroup.mem_center_iff.mp (hS ⟨b,rfl⟩) (z a)).symm
  let g := centralPushoutLift D hc (kernelToCenter p) S.inl z.toMonoidHom hcomm
    (MonoidHom.ext fun k => (hk k).symm)
  have hgi (b) : g (R.inl b) = S.inl b := by
    change S.inl b * z 1 = _
    rw [map_one,mul_one]
  have hga (a) : g (changeKernelMap D hc p a) = z a := by
    change S.inl 1 * z a = _
    rw [map_one,one_mul]
  have hgp (x) : S.rightHom (g x) = R.rightHom x := by
    obtain ⟨⟨b,a⟩,rfl⟩ := QuotientGroup.mk'_surjective N x
    change S.rightHom (S.inl b * z a) = D.rightHom a
    rw [map_mul,S.rightHom_inl,one_mul,hz]
  have hg : Continuous g := hq.isQuotientMap.continuous_iff.mpr
    ((he.isClosedEmbedding.continuous.comp continuous_fst).mul (z.continuous.comp continuous_snd))
  have hp : IsProperMap g := by
    apply isProperMap_of_comp_of_t2 hg he.isOpenQuotientMap.continuous
    rw [show S.rightHom ∘ g = R.rightHom from funext hgp]
    exact compactKernel_proper R hr
  let e := MulEquiv.ofBijective g (coverMap_bijective R S g hgi hgp)
  let t := e.toEquiv.toHomeomorphOfContinuousClosed hg hp.isClosedMap
  exact ⟨{ e with continuous_toFun := hg, continuous_invFun := t.symm.continuous }, hgi, hga, hgp⟩

/-- A comparison inducing an injective kernel map into a compact kernel is injective, and it
identifies the target extension and its finite pushouts with pushouts of the source. -/
theorem realPushout : RealPushoutStatement.{u,v,w,r,s} := by
  intro U X S C Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D hc R hr hD hR p z hp hk hz
  refine ⟨?_,hk,hz,pushoutOfCompactTarget D hc R hr hD hR p z hk hz,?_⟩
  · apply (injective_iff_map_eq_one z).mpr
    intro x hx
    obtain ⟨k,rfl⟩ := (hD.mulExact x).mp (by rw [← hz,hx,map_one])
    rw [hk, map_eq_one_iff R.inl R.inl_injective, map_eq_one_iff p hp] at hx
    rw [hx,map_one]
  intro n _ χ
  obtain ⟨ht,h₂,_,hc',he',hu,hk',_⟩ := compactPushoutAt.{r,s,w,0,0} C Y S _ R hr hR χ
  let v : Y →ₜ* _ := ⟨changeKernelMap R hr χ,hu⟩
  refine @pushoutOfCompactTarget U X S _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht _ _ _ h₂ _
    D hc (changeKernel R hr χ) hc' hD he' (χ.comp p) (v.comp z) ?_ ?_
  · intro k
    exact (congrArg v (hk k)).trans (hk' (p k))
  · intro x
    exact hz x

end Langlands.Endoscopy.Cover
