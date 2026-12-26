import Langlands.Endoscopy.Cover.AbelianDescent
import Langlands.Endoscopy.Cover.SplitQuotientProof
import Langlands.HarmonicAnalysis.CompactCharacterCompleteness

/-! # Proof of the descent criterion for central covers -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s t

/-- In the pullback defining the presentation, a commutator has trivial
covering torus coordinate. The same calculation works for the new kernel. -/
theorem presentationCokernel : PresentationCokernel.{u,v,w,r,s,t} := by
  constructor
  · intro K A T U H G _ _ _ _ _ _ P D σ hσ x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ y
    let z := a * b * (b * a)⁻¹
    have h1 : z.val.1 = 1 := by
      change a.val.1 * b.val.1 * (b.val.1 * a.val.1)⁻¹ = 1
      rw [mul_comm a.val.1, mul_inv_cancel]
    have h2 : z.val.2 ∈ P.torus.ker := by
      change P.torus z.val.2 = 1
      rw [← show D.rightHom z.val.1 = P.torus z.val.2 from z.property, h1, map_one]
    refine ⟨⟨z.val.2,h2⟩,?_⟩
    rw [← map_mul, ← map_mul, ← map_inv, ← map_mul]
    exact congrArg (P.quotientMap D σ hσ) (Subtype.ext (Prod.ext h1.symm rfl))
  intro K X G H B J _ _ _ _ _ _ _ _ D hc i z j h hj
  constructor
  · intro x y
    obtain ⟨a,ha⟩ := h x y
    obtain ⟨b,rfl⟩ := hj a
    exact ⟨b,ha⟩
  intro x y
  let N := centralPushoutRelation D hc (kernelToCenter z)
  obtain ⟨⟨a,x⟩,rfl⟩ := QuotientGroup.mk'_surjective N x
  obtain ⟨⟨b,y⟩,rfl⟩ := QuotientGroup.mk'_surjective N y
  obtain ⟨c,hc'⟩ := h x y
  refine ⟨c,?_⟩
  rw [← map_mul, ← map_mul, ← map_inv, ← map_mul]
  apply congrArg (QuotientGroup.mk' N)
  refine Prod.ext ?_ hc'
  change 1 = a*b*(b*a)⁻¹
  rw [mul_comm a, mul_inv_cancel]

section
variable {K : Type u} {X : Type v} {G : Type w} {U : Type r} {C : Type s} {H : Type t}
  [CommGroup K] [Group X] [Group G] [Group U] [CommGroup C] [Group H]
  (D : GroupExtension K X G) (R : GroupExtension U G C)
  (hc : D.inl.range ≤ Subgroup.center X) (p : H →* U) (i : H →* X)
  (he : D.rightHom.comp i = R.inl.comp p)

include he in
theorem lift_kernel_iff (h : H) : i h ∈ D.inl.range ↔ p h = 1 := by
  rw [D.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    show D.rightHom (i h) = R.inl (p h) from DFunLike.congr_fun he h]
  exact (map_eq_one_iff _ R.inl_injective)

theorem AbelianCokernel.normal (h : AbelianCokernel i) : i.range.Normal where
  conj_mem y hy x := by
    have m := i.range.mul_mem (h x y) hy
    rw [mul_inv_rev, mul_assoc (x*y), inv_mul_cancel_right] at m
    exact m

theorem AbelianCokernel.commutative [i.range.Normal] (h : AbelianCokernel i) :
    ∀ a b : SplitQuotient i, a*b = b*a := by
  intro a b
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ b
  rw [← map_mul, ← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr (h x y)

variable [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace C]

include he in
/-- A descent gives a map from the perfect group into the central kernel,
which must be trivial. -/
theorem descent_kills [Group.IsPerfect H] (hd : Descends D R) : p.ker ≤ i.ker := by
  obtain ⟨Y,_,_,_,B,a,hc',_,ha,hb,_⟩ := hd
  have hB : IsCentralExtension B.rightHom :=
    ⟨B.rightHom_surjective, B.range_inl_eq_ker_rightHom ▸ hc'⟩
  have ht : a.toMonoidHom.comp i = 1 := by
    apply hB.hom_eq_of_comp_eq
    apply MonoidHom.ext
    intro h
    change B.rightHom (a.toMonoidHom (i h)) = B.rightHom 1
    rw [← MonoidHom.comp_apply, hb]
    change R.rightHom (D.rightHom (i h)) = B.rightHom 1
    rw [show D.rightHom (i h) = R.inl (p h) from DFunLike.congr_fun he h,
      R.rightHom_inl, map_one]
  intro h hh
  obtain ⟨k,hk⟩ := (lift_kernel_iff D R p i he h).mpr hh
  have hk' : k = 1 := B.inl_injective (by
    rw [← ha, MonoidHom.comp_apply, hk, map_one]
    exact DFunLike.congr_fun ht h)
  exact MonoidHom.mem_ker.mpr (hk.symm.trans (by rw [hk',map_one]))

theorem DescendsBy.descends (hd : DescendsBy D R i) : Descends D R := by
  obtain ⟨Y,_,_,_,_,_,B,a,h,_⟩ := hd
  exact ⟨Y,inferInstance,inferInstance,inferInstance,B,a,h⟩

/-- Characters of a compact subgroup extend when the ambient abelian
group has enough characters to separate points. -/
theorem extend_compact [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    {Y : Type v} [CommGroup Y] [TopologicalSpace Y] (b : K →ₜ* Y)
    (hb : Function.Injective b) (hs : CircleSeparates Y) (z : K →ₜ* Circle) :
    ∃ ψ : Y →ₜ* Circle, ψ.comp b = z := by
  let res : PontryaginDual Y →* PontryaginDual K :=
    { toFun := fun ψ => ContinuousMonoidHom.comp ψ b
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hr : Function.Surjective res := by
    apply MonoidHom.range_eq_top.mp
    apply HarmonicAnalysis.CompactCharacterCompleteness.eq_top_of_separates
    intro k l hkl
    obtain ⟨ψ,hψ⟩ := hs (b k) (b l) (hb.ne hkl)
    exact ⟨⟨res ψ,ψ,rfl⟩,hψ⟩
  exact hr z

theorem DescendsBy.genuine [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    (hs : LCASeparation.{v}) (hd : DescendsBy D R i) : AllCircleGenuine D hc := by
  obtain ⟨Y,_,_,_,_,_,B,a,⟨_,hB,ha,_⟩,_⟩ := hd
  intro z
  let b : K →ₜ* Y := ⟨B.inl,hB.isClosedEmbedding.continuous⟩
  obtain ⟨ψ,hψ⟩ := extend_compact b B.inl_injective (hs Y) z
  let ε : Circle →ₜ* ℂˣ :=
    ⟨Circle.toUnits, Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val⟩
  let θ := ε.comp (ψ.comp a)
  have ht (k : K) : θ (D.inl k) = Circle.toUnits (z k) := by
    change ε (ψ (a.toMonoidHom.comp D.inl k)) = _
    rw [ha]
    exact congrArg ε (DFunLike.congr_fun hψ k)
  let f := centralPushoutLift D hc (kernelToCenter z) Circle.toUnits
    θ.toMonoidHom (fun _ _ => Commute.all _ _) (MonoidHom.ext fun k => (ht k).symm)
  have hf : Continuous f := by
    apply (QuotientGroup.isQuotientMap_mk (centralPushoutRelation D hc
      (kernelToCenter z))).continuous_iff.mpr
    change Continuous (fun y : Circle × X => ε y.1 * θ y.2)
    exact (ε.continuous.comp continuous_fst).mul (θ.continuous.comp continuous_snd)
  refine ⟨⟨⟨f,hf⟩,?_⟩⟩
  intro c
  change Circle.toUnits c * θ 1 = Circle.toUnits c
  rw [map_one, mul_one]

omit [TopologicalSpace G] [TopologicalSpace C] in
include he in
theorem genuine_kills [Group.IsPerfect H] (hsep : CircleSeparates K)
    (hg : AllCircleGenuine D hc) : p.ker ≤ i.ker := by
  intro h hh
  obtain ⟨k,hk⟩ := (lift_kernel_iff D R p i he h).mpr hh
  have hk' : k = 1 := by
    by_contra hn
    obtain ⟨z,hz⟩ := hsep k 1 hn
    obtain ⟨θ⟩ := hg z
    let f := θ.val.toMonoidHom.comp ((changeKernelMap D hc z).comp i)
    have ht : f h = 1 :=
      Abelianization.commutator_subset_ker f Group.IsPerfect.mem_commutator
    have ha : (changeKernel D hc z).inl (z k) = changeKernelMap D hc z (D.inl k) :=
      DFunLike.congr_fun (centralPushout_agree D hc (kernelToCenter z)) k
    have hu : Circle.toUnits (z k) = 1 := by
      rw [← θ.property, ha, hk]
      exact ht
    apply hz
    rw [map_one]
    exact Subtype.ext (congrArg Units.val hu)
  exact MonoidHom.mem_ker.mpr (hk.symm.trans (by rw [hk',map_one]))

variable [TopologicalSpace U] [TopologicalSpace H]

include he hc in
/-- Descend the lift through the open quotient onto the simply connected
image, then use topological recovery from the quotient by that lift. -/
theorem descent_quotient [IsTopologicalGroup X] [T2Space X] [T2Space G]
    [CompactSpace K] [LocallyCompactSpace X] (hD : TopologicalGroup.IsSES D.inl D.rightHom)
    (hR : TopologicalGroup.IsSES R.inl R.rightHom) (hp : IsOpenQuotientMap p) (hi : Continuous i)
    (h : AbelianCokernel i) (hk : p.ker ≤ i.ker) : DescendsBy D R i := by
  let j := p.liftOfSurjective hp.surjective ⟨i,hk⟩
  have hj (a : H) : j (p a) = i a := by simp [j]
  have hjc : Continuous j := hp.isQuotientMap.continuous_iff.mpr (by
    rwa [show (j ∘ p) = i from funext hj])
  have hr : j.range = i.range := by
    ext x
    exact ⟨fun ⟨u,hu⟩ => by
      obtain ⟨a,rfl⟩ := hp.surjective u
      exact ⟨a,(hj a).symm.trans hu⟩, fun ⟨a,ha⟩ => ⟨p a,(hj a).trans ha⟩⟩
  have hab : AbelianCokernel j := fun x y => by rw [hr]; exact h x y
  have : j.range.Normal := AbelianCokernel.normal j hab
  have hl : D.rightHom.comp j = R.inl := by
    apply MonoidHom.ext
    intro u
    obtain ⟨a,rfl⟩ := hp.surjective u
    rw [MonoidHom.comp_apply, hj]
    exact DFunLike.congr_fun he a
  obtain ⟨ht,h₂,hL,hc',hS,hb,ho⟩ := splitQuotient _ _ _ _ _ D R hc hD hR j hl hjc
  let : CommGroup (SplitQuotient j) := { (inferInstance : Group (SplitQuotient j)) with
    mul_comm := AbelianCokernel.commutative j hab }
  let q : X →ₜ* SplitQuotient j := ⟨QuotientGroup.mk' j.range, QuotientGroup.continuous_mk⟩
  refine ⟨SplitQuotient j,inferInstance,inferInstance,ht,h₂,hL,splitQuotientExtension D R j hl,
    q,⟨hc',hS,rfl,rfl,hb,ho⟩,QuotientGroup.isOpenQuotientMap_mk,?_⟩
  exact (QuotientGroup.ker_mk' j.range).trans hr

end

theorem abelianDescent : AbelianDescentStatement.{u,v,w,r,s,t} := by
  refine ⟨presentationCokernel,?_,?_⟩
  · intro Z _ _ _ k l h
    by_contra! hn
    apply h
    apply PontryaginDual.ext
    intro z
    apply hn
      { toFun := fun χ : PontryaginDual Z => χ z
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        continuous_toFun := by
          change Continuous (fun χ : Z →ₜ* Circle => χ z)
          exact continuous_eval_const z }
  · intro hs K X G U C H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D R hc hD hR hsep p i hp hi he hab
    have hd := descent_quotient D R hc p i he hD hR hp hi hab
    refine ⟨lift_kernel_iff D R p i he,
      ⟨fun h => DescendsBy.descends D R i (hd h), descent_kills D R p i he⟩,
      ⟨fun h => DescendsBy.genuine D R hc i hs (hd h), genuine_kills D R hc p i he hsep⟩,
      hd, fun hinj => hd ?_⟩
    intro h hh
    have : h = 1 := hinj ((MonoidHom.mem_ker.mp hh).trans (map_one p).symm)
    exact MonoidHom.mem_ker.mpr (by rw [this, map_one])

end Langlands.Endoscopy.Cover
