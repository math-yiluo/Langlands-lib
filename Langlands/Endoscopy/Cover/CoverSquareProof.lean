import Langlands.Endoscopy.Cover.CoverSquare
import Langlands.Endoscopy.Cover.CompactPushoutProof

/-! # Proof of pullback recovery after changing the kernel -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s t

/-- With equal compact kernels the comparison is already cartesian. -/
theorem cartesian_of_over {B A S E G : Type*} [CommGroup B] [Group A] [Group S] [Group E] [Group G]
    [TopologicalSpace B] [TopologicalSpace A] [TopologicalSpace S] [TopologicalSpace E]
    [CompactSpace B] [IsTopologicalGroup A] [T2Space S] [T2Space E]
    (D : GroupExtension B A S) (R : GroupExtension B E G)
    (hD : TopologicalGroup.IsSES D.inl D.rightHom)
    (d : S →* G) (z : A →ₜ* E) (hz : Over D R (MonoidHom.id B) d z.toMonoidHom) :
    CartesianCover R D d z.toMonoidHom := by
  let f := pullbackLift R.rightHom d z.toMonoidHom D.rightHom (MonoidHom.ext hz.2)
  have hb : Function.Bijective f := by
    apply coverMap_bijective D (pullbackExtension R d) f _ (fun _ => rfl)
    intro b
    exact Subtype.ext (Prod.ext (hz.1 b) (D.rightHom_inl b))
  have hf : Continuous f := (z.continuous.prodMk hD.isOpenQuotientMap.continuous).subtype_mk _
  have hp : IsProperMap f := by
    apply isProperMap_of_comp_of_t2 hf (continuous_snd.comp continuous_subtype_val)
    exact compactKernel_proper D hD
  let e := MulEquiv.ofBijective f hb
  let t := e.toEquiv.toHomeomorphOfContinuousClosed hf hp.isClosedMap
  exact ⟨hz,{ e with continuous_toFun := hf, continuous_invFun := t.symm.continuous },
    fun _ => rfl,fun _ => rfl⟩

theorem coverSquare : CoverSquareStatement.{u,v,w,r,s,t} := by
  intro K A S B E G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D R hc hR hD he p d z hz
  let C := changeKernel D hc p
  let N := centralPushoutRelation D hc (kernelToCenter p)
  obtain ⟨ht,_,_,_,hC,_⟩ := compactPushoutAt.{u,v,w,r,s} K A S B D hc hD p
  have hcomm : ∀ b a, Commute (R.inl b) (z.toMonoidHom a) := fun b a =>
    (Subgroup.mem_center_iff.mp (hR ⟨b,rfl⟩) (z a)).symm
  let g := centralPushoutLift D hc (kernelToCenter p) R.inl z.toMonoidHom hcomm
    (MonoidHom.ext fun k => (hz.1 k).symm)
  have hg : Continuous g := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    ((he.isClosedEmbedding.continuous.comp continuous_fst).mul (z.continuous.comp continuous_snd))
  have ho : Over C R (MonoidHom.id B) d g := by
    constructor
    · intro b
      change R.inl b * z 1 = R.inl b
      rw [map_one,mul_one]
    · intro x
      obtain ⟨⟨b,a⟩,rfl⟩ := QuotientGroup.mk'_surjective N x
      change R.rightHom (R.inl b * z a) = d (D.rightHom a)
      rw [map_mul,R.rightHom_inl,one_mul]
      exact hz.2 a
  have ha (a : A) : g (changeKernelMap D hc p a) = z a := by
    change R.inl 1 * z a = z a
    rw [map_one,one_mul]
  refine ⟨⟨g,hg⟩,⟨cartesian_of_over C R hC d ⟨g,hg⟩ ho,ha⟩,?_⟩
  rintro y ⟨hy,hya⟩
  have h : y.toMonoidHom = g := by
    apply centralPushout_hom_ext D hc (kernelToCenter p)
    · exact MonoidHom.ext fun b => (hy.1.1 b).trans (ho.1 b).symm
    · exact MonoidHom.ext fun a => (hya a).trans (ha a).symm
  exact DFunLike.ext _ _ fun x => DFunLike.congr_fun h x

end Langlands.Endoscopy.Cover
