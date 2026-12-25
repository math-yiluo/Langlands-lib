import Langlands.Endoscopy.Cover.TorusDescent
import Langlands.Endoscopy.Cover.CoverSquareProof

/-! # Descent by agreement over the kernel -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s t m n l

/-- Openness and surjectivity survive base change of the quotient. -/
theorem pullbackFst_openQuotient {Y S R : Type*} [Group Y] [Group S] [Group R]
    [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace R]
    (p : Y →* S) (q : R →* S) (hp : Continuous p) (hq : IsOpenQuotientMap q) :
    IsOpenQuotientMap (pullbackFst p q) := by
  refine ⟨?_, continuous_fst.comp continuous_subtype_val, ?_⟩
  · intro y
    obtain ⟨z,hz⟩ := hq.surjective (p y)
    exact ⟨⟨(y,z),hz.symm⟩,rfl⟩
  intro U hU
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨⟨y,z⟩,hyz⟩,h,rfl⟩
  obtain ⟨I,J,hI,hJ,hi,hj,hij⟩ := isOpen_prod_iff.mp hV y z h
  have he : y ∈ I ∩ p ⁻¹' (q '' J) := ⟨hi,z,hj,Eq.symm hyz⟩
  apply Filter.mem_of_superset ((hI.inter ((hq.isOpenMap _ hJ).preimage hp)).mem_nhds he)
  rintro a ⟨ha,b,hb,hab⟩
  exact ⟨⟨(a,b),hab.symm⟩,hij ⟨ha,hb⟩,rfl⟩

theorem torusDescentAt : TorusDescentAt.{u,v,w,r,s,t,m,n} := by
  intro K A R B Y S X G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    D T E hc ht he hD hT hE p q hq d a b ha hb hag
  let C := changeKernel D hc p
  let i := changeKernelMap D hc p
  obtain ⟨f,⟨⟨hf,e,ef,ec⟩,hfa⟩,_⟩ := coverSquare _ _ _ _ _ _ D T hc ht hD hT p q a ha
  obtain ⟨j,⟨hj,hjb⟩,hjuniq⟩ := coverSquare _ _ _ _ _ _ D E hc he hD hE p (d.comp q) b hb
  have hfo : IsOpenQuotientMap f := by
    have h := pullbackFst_openQuotient T.rightHom q hT.isOpenQuotientMap.continuous hq
    rw [show (⇑f) = pullbackFst T.rightHom q ∘ e from funext fun x => (ef x).symm]
    exact h.comp e.toHomeomorph.isOpenQuotientMap
  have hk : f.toMonoidHom.ker ≤ j.toMonoidHom.ker := by
    intro x hx
    change f x = 1 at hx
    have hq1 : q (C.rightHom x) = 1 := (hf.2 x).symm.trans (by
      change T.rightHom (f x) = 1
      rw [hx,map_one])
    obtain ⟨y,k,hy,hty,hey⟩ := hag _ hq1
    have hxy : x = (C.inl k)⁻¹ * i y := by
      apply e.injective
      apply Subtype.ext
      apply Prod.ext
      · rw [ef, ef]
        change f x = f ((C.inl k)⁻¹ * i y)
        rw [hx, map_mul, map_inv]
        have hfk : f (C.inl k) = T.inl k := hf.1 k
        rw [hfk, show f (i y) = T.inl k from (hfa y).trans hty, inv_mul_cancel]
      · rw [ec,ec,map_mul,map_inv,GroupExtension.rightHom_inl,inv_one,one_mul]
        exact hy.symm
    change j x = 1
    have hjk : j (C.inl k) = E.inl k := hj.1.1 k
    rw [hxy,map_mul,map_inv,hjk,show j (i y) = E.inl k from (hjb y).trans hey,inv_mul_cancel]
  let g := f.toMonoidHom.liftOfSurjective hfo.surjective ⟨j.toMonoidHom,hk⟩
  have hg (x) : g (f x) = j x := by
    change g (f.toMonoidHom x) = j.toMonoidHom x
    simp only [g, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
  have hgcont : Continuous g := hfo.isQuotientMap.continuous_iff.mpr (by
    rw [show (g ∘ f) = j from funext hg]; exact j.continuous)
  have ho : Over T E (MonoidHom.id B) d g := by
    constructor
    · intro k
      rw [← show f (C.inl k) = T.inl k from hf.1 k,hg]
      exact hj.1.1 k
    · intro y
      obtain ⟨x,rfl⟩ := hfo.surjective y
      rw [hg,show T.rightHom (f x) = q (C.rightHom x) from hf.2 x]
      exact hj.1.2 x
  refine ⟨⟨g,hgcont⟩, ⟨cartesian_of_over T E hT d ⟨g,hgcont⟩ ho,?_⟩,?_⟩
  · intro x
    change g (a x) = b x
    rw [← hfa,hg,hjb]
  rintro z ⟨hz,hza⟩
  have hzj : z.comp f = j := by
    apply hjuniq
    obtain ⟨htop,_,_,_,hC,_⟩ := compactPushoutAt.{u,v,w,r,m} _ _ _ _ D hc hD p
    refine ⟨cartesian_of_over C E hC _ _ ⟨?_,?_⟩, ?_⟩
    · intro k
      exact (congrArg z (hf.1 k)).trans (hz.1.1 k)
    · intro x
      exact (hz.1.2 (f x)).trans (congrArg d (hf.2 x))
    · intro x
      exact (congrArg z (hfa x)).trans (hza x)
  apply DFunLike.ext
  intro y
  obtain ⟨x,rfl⟩ := hfo.surjective y
  exact (DFunLike.congr_fun hzj x).trans (hg x).symm

theorem pushLiftAt : PushLiftAt.{r,s,t,m,n,l} := by
  intro B Y S X G C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T E ht he hT hE d g hg p
  obtain ⟨hc,h₂,_,hcen,hs,hi,hi',_⟩ := compactPushoutAt.{r,m,n,l,s} _ _ _ _ E he hE p
  let i : X →ₜ* CentralPushout E he (kernelToCenter p) := ⟨changeKernelMap E he p,hi⟩
  apply coverSquare _ _ _ _ _ _ T (changeKernel E he p) ht hcen hT hs p d (i.comp g)
  exact ⟨fun k => (congrArg i (hg.1 k)).trans (hi' k), fun y => hg.2 y⟩

theorem torusDescent : TorusDescentStatement.{u,v,w,r,s,t,m,n,l} :=
  ⟨torusDescentAt,pushLiftAt⟩

end Langlands.Endoscopy.Cover
