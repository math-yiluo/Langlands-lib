import Langlands.Endoscopy.Cover.CompactPushout
import Langlands.Endoscopy.Cover.SplitQuotientProof
import Langlands.Endoscopy.Cover.DualPullbackProof

/-! # Topological pushouts and the torus evaluation model -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s

/-- A homomorphism of extensions inducing the identity on both outside groups
is bijective. -/
theorem coverMap_bijective {B X Y T : Type*} [Group B] [Group X] [Group Y] [Group T]
    (R : GroupExtension B X T) (S : GroupExtension B Y T) (g : X →* Y)
    (hi : ∀ b, g (R.inl b) = S.inl b) (hp : ∀ x, S.rightHom (g x) = R.rightHom x) :
    Function.Bijective g := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have hm : x ∈ R.inl.range := by
      rw [R.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← hp, hx, map_one]
    obtain ⟨b,rfl⟩ := hm
    rw [hi, map_eq_one_iff S.inl S.inl_injective] at hx
    rw [hx,map_one]
  intro y
  obtain ⟨x,hx⟩ := R.rightHom_surjective (S.rightHom y)
  have hm : y * (g x)⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hp, hx, mul_inv_cancel]
  obtain ⟨b,hb⟩ := hm
  exact ⟨R.inl b * x, by rw [map_mul, hi, hb, inv_mul_cancel_right]⟩

/-- Compactness of the kernels makes the comparison with any compatible
central topological extension a homeomorphism. -/
theorem compactPushoutAt : CompactPushoutAt.{u,v,w,r,s} := by
  intro K A T B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D hc h p
  let N := centralPushoutRelation D hc (kernelToCenter p)
  let R := changeKernel D hc p
  have hclosed : IsClosed (N : Set (B × A)) := by
    change IsClosed (Set.range fun k : K => ((p k)⁻¹, D.inl k))
    exact (isCompact_range (p.continuous.inv.prodMk h.isClosedEmbedding.continuous)).isClosed
  have ht : T2Space (CentralPushout D hc (kernelToCenter p)) := inferInstance
  have hq := QuotientGroup.isOpenQuotientMap_mk (N := N)
  have ho : IsOpenQuotientMap R.rightHom :=
    hq.of_comp_iff.mp (h.isOpenQuotientMap.comp isOpenQuotientMap_snd)
  have hi : Continuous R.inl := hq.continuous.comp (continuous_id.prodMk continuous_const)
  have hr : TopologicalGroup.IsSES R.inl R.rightHom :=
    ⟨hi.isClosedEmbedding R.inl_injective, ho,
      MonoidHom.mulExact_iff.mpr R.range_inl_eq_ker_rightHom.symm⟩
  refine ⟨inferInstance,ht,inferInstance,centralPushoutExtension_central D hc _ mul_comm,
    hr,hq.continuous.comp (continuous_const.prodMk continuous_id),
    fun k => (DFunLike.congr_fun (centralPushout_agree D hc (kernelToCenter p)) k).symm,?_⟩
  intro E _ _ _ _ S hS he z hz hk
  have hcomm : ∀ b a, Commute (S.inl b) (z.toMonoidHom a) := fun b a =>
    (Subgroup.mem_center_iff.mp (hS ⟨b,rfl⟩) (z a)).symm
  let g := centralPushoutLift D hc (kernelToCenter p) S.inl z.toMonoidHom hcomm
    (MonoidHom.ext fun k => (hk k).symm)
  have hgi : ∀ b, g (R.inl b) = S.inl b := fun b => by
    change S.inl b * z 1 = _
    rw [map_one, mul_one]
  have hga : ∀ a, g (changeKernelMap D hc p a) = z a := fun a => by
    change S.inl 1 * z a = _
    rw [map_one, one_mul]
  have hgp : ∀ x, S.rightHom (g x) = R.rightHom x := by
    intro x
    obtain ⟨⟨b,a⟩,rfl⟩ := QuotientGroup.mk'_surjective N x
    change S.rightHom (S.inl b * z a) = D.rightHom a
    rw [map_mul, S.rightHom_inl, one_mul]
    exact DFunLike.congr_fun hz a
  have hg : Continuous g := hq.isQuotientMap.continuous_iff.mpr
    ((he.isClosedEmbedding.continuous.comp continuous_fst).mul (z.continuous.comp continuous_snd))
  have hp : IsProperMap g := by
    apply isProperMap_of_comp_of_t2 hg he.isOpenQuotientMap.continuous
    rw [show S.rightHom ∘ g = R.rightHom from funext hgp]
    exact compactKernel_proper R hr
  let e := MulEquiv.ofBijective g (coverMap_bijective R S g hgi hgp)
  let t := e.toEquiv.toHomeomorphOfContinuousClosed hg hp.isClosedMap
  exact ⟨{ e with continuous_toFun := hg, continuous_invFun := t.symm.continuous }, hgi, hga, hgp⟩

/-- The indexed extension receives the pseudo-universal torus extension over
the identity on the base and along the dual of the first coordinate. -/
theorem indexedPushoutAt : IndexedPushoutAt.{u,v,w,r} := by
  intro Γ M N _ _ _ _ ρ τ f W _ _ q Y _ _ _ a T _ _ _ _ _ L hL hd
  obtain ⟨hl,hD,-⟩ := dualPullbackExact _ _ T (negativeDifferential ρ q)
    (unitaryCorrespondence ρ q L hL) hd
  obtain ⟨-,hS,-⟩ := dualPullbackExact _ _ T (familyIndex f q a) (familyLLC f q a L hL)
    (family_surjective f q a hd)
  obtain ⟨-,-,-,-,-,-,-,compare⟩ := compactPushoutAt _ _ _ _
    (universalTorusExtension ρ q L hL hd) (universalTorusCentral ρ q L hL hd) hD
    (familyKernelMap f a)
  apply compare _ (familyExtension f q a L hL hd) (by rw [Subgroup.center_eq_top]; exact le_top)
    hS (toFamily f q a L hL) rfl
  intro κ
  apply Subtype.ext
  refine Prod.ext rfl ?_
  apply PontryaginDual.ext
  intro x
  exact congrArg κ x.property

/-- Compact change of kernel and identification of the torus evaluation model. -/
theorem compactPushout : CompactPushoutStatement.{u,v,w,r,s} :=
  ⟨compactPushoutAt, indexedPushoutAt⟩

end Langlands.Endoscopy.Cover
