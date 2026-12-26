import Langlands.Endoscopy.Cover.RealGroup
import Langlands.Endoscopy.Cover.RealTorusProof
import Langlands.Endoscopy.Cover.PresentationProof

/-! # Descent of the real torus comparison to the real group cover -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory Representation

universe u v r s w l

namespace RealPresentation

variable {Γ M N Z : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  [AddCommGroup N] [AddCommGroup Z] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  {π : Representation ℤ Γ Z} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
  {T U G : Type r} {H : Type s} [CommGroup T] [CommGroup U] [Group G] [Group H]
  [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace H]
  {A : Type w} [CommGroup A] [TopologicalSpace A] {X : Type l} [Group X] [TopologicalSpace X]
  {P : TorusPresentation U H G T} {f : IntertwiningMap τ ρ} {p : IntertwiningMap ρ π}
  {L : TorusInput ρ q T} {J : TorusInput τ q U}
  {D : GroupExtension (RealKernel ρ) A T} {B : GroupExtension (RealKernel π) X G}
  {F : ∀ t : TwoCocycle ρ, ParameterCochain t q → (A →ₜ* ℂˣ)}
  (V : RealPresentation P f p J D B F)

omit [TopologicalSpace T] in
/-- The relations over the simply connected torus together with periods
    generate all the relations of the classical presentation. -/
private theorem factor {Y : Type*} [Group Y] [TopologicalSpace Y]
    (b : Pullback D.rightHom P.torus →* Y) (hb : Continuous b)
    (k : RealKernel π →* Y) (hp : Function.Surjective p)
    (hperiods : ∀ m : M, b ((pullbackExtension D P.torus).inl (.ofAdd (Coinvariants.mk ρ m))) =
      k (.ofAdd (Coinvariants.mk π (p m))))
    (hrel : ∀ u : U, ∃ x : Pullback D.rightHom P.torus, x.val.2 = P.row.inl u⁻¹ ∧ V.descend x = 1 ∧ b x = 1) :
    ∃ j : X →ₜ* Y, (∀ x, j (V.descend x) = b x) ∧ ∀ z, j (B.inl z) = k z := by
  let Q := pullbackExtension D P.torus
  have hk : V.descend.ker ≤ b.ker := by
    intro x hx
    change V.descend x = 1 at hx
    have hm : x.val.2 ∈ P.row.inl.range := by
      rw [P.row.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← V.projection, hx, map_one]
    obtain ⟨u,hu⟩ := hm
    obtain ⟨y,hy,hv,hy'⟩ := hrel u
    have hz : x * y ∈ Q.inl.range := by
      rw [Q.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      change x.val.2 * y.val.2 = 1
      rw [hy,map_inv,hu,mul_inv_cancel]
    obtain ⟨a,ha⟩ := hz
    obtain ⟨m,hm⟩ := Coinvariants.mk_surjective ρ a.toAdd
    rw [← show Multiplicative.ofAdd (Coinvariants.mk ρ m) = a from congrArg Multiplicative.ofAdd hm] at ha
    have he : Multiplicative.ofAdd (Coinvariants.mk π (p m)) = 1 := by
      apply B.inl_injective
      rw [← V.periods,ha,map_mul,hx,hv,mul_one,map_one]
    have hyx := hperiods m
    rw [ha,map_mul,hy',mul_one,he,map_one] at hyx
    exact hyx
  let j := V.descend.liftOfSurjective V.quotient.surjective ⟨b,hk⟩
  have hj (x) : j (V.descend x) = b x := by
    simp only [j, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
  have hc : Continuous j := V.quotient.isQuotientMap.continuous_iff.mpr (by
    rw [show j ∘ V.descend = b from funext hj]; exact hb)
  refine ⟨⟨j,hc⟩,hj,?_⟩
  intro z
  obtain ⟨n,hn⟩ := Coinvariants.mk_surjective π z.toAdd
  obtain ⟨m,rfl⟩ := hp n
  change j (B.inl z) = k z
  rw [← show Multiplicative.ofAdd (Coinvariants.mk π (p m)) = z from congrArg Multiplicative.ofAdd hn,
    ← V.periods,hj,hperiods]

variable (σ : U →* FamilyCover f q (MonoidHom.id _) L.llc L.ordinary)
  (hσ : (L.fullRow f).rightHom.comp σ = P.torusMap)
  (g : A →ₜ* L.Total) (hg : ∀ a, L.row.rightHom (g a) = D.rightHom a)

private abbrev aux := (toFamily f q (MonoidHom.id _) L.llc L.ordinary).comp g

omit [TopologicalSpace U] in
private theorem continuous_map : Continuous (realPresentationMap P f L D σ hσ g hg) := by
  have hq : Continuous (P.quotientMap (L.fullRow f) σ hσ) := QuotientGroup.continuous_mk
  exact hq.comp (((aux (f := f) g).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val) |>.subtype_mk _)

omit [TopologicalSpace U] [TopologicalSpace H] in
private theorem image_period (m : RealKernel ρ) (a : PontryaginDual (TwoCocycle ρ))
    (he : g (D.inl m) = L.row.inl a) :
    realPresentationMap P f L D σ hσ g hg ((pullbackExtension D P.torus).inl m) =
      (P.extension (L.fullRow f) σ hσ).inl (familyKernelMap f (MonoidHom.id _) a) := by
  apply congrArg (P.quotientMap (L.fullRow f) σ hσ)
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change toFamily f q (MonoidHom.id _) L.llc L.ordinary (g (D.inl m)) = _
  rw [he]
  apply Subtype.ext
  refine Prod.ext rfl ?_
  apply PontryaginDual.ext
  intro x
  exact congrArg a x.property

set_option maxHeartbeats 750000 in
private theorem image_relation (h : ∀ n, p (f n) = 0)
    (he : ∀ u x, Circle.toUnits ((σ u).val.2 x) = J.llc (correctedCocycle f q (MonoidHom.id _) x) u)
    (hv : ∀ a b, (g a).val.2 b = circlePart (F _ (boundedParameter ρ q b) a)) (u : U) :
    ∃ x : Pullback D.rightHom P.torus, x.val.2 = P.row.inl u⁻¹ ∧ V.descend x = 1 ∧
      ∃ k, realPresentationMap P f L D σ hσ g hg x = (P.extension (L.fullRow f) σ hσ).inl k ∧
        PontryaginDual.map (centralPair f p h) k = 1 := by
  obtain ⟨x,hx,hd,hr⟩ := V.restrict u
  let C := L.fullRow f
  let a := aux (f := f) g x.val.1
  have hm : a * (σ u)⁻¹ ∈ C.inl.range := by
    rw [C.range_inl_eq_ker_rightHom,MonoidHom.mem_ker,map_mul,map_inv]
    have h₁ : C.rightHom a = P.torus x.val.2 := (hg x.val.1).trans x.property
    have h₂ : C.rightHom (σ u) = (P.torus (P.row.inl u))⁻¹ := DFunLike.congr_fun hσ u
    rw [h₁,h₂,hx,map_inv,map_inv,mul_inv_cancel]
  obtain ⟨k,hk⟩ := hm
  refine ⟨x,hx,hd,k,?_,?_⟩
  · let j := P.quotientMap C σ hσ
    let y : Pullback C.rightHom P.torus := ⟨(a,x.val.2),(hg x.val.1).trans x.property⟩
    have h₁ : j (P.relation C σ hσ u) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
    change j y = j ((pullbackExtension C P.torus).inl k)
    refine (mul_one (j y)).symm.trans ?_
    rw [← h₁,← map_mul]
    apply congrArg j
    apply Subtype.ext
    refine Prod.ext hk.symm ?_
    change x.val.2 * P.row.inl u = 1
    rw [hx,map_inv,inv_mul_cancel]
  · apply PontryaginDual.ext
    intro t
    obtain ⟨b,hb⟩ := L.lifting (adjointCocycle p t)
    let y : FamilyPairs f q (MonoidHom.id _) := ⟨(b,centralPair f p h t),hb⟩
    have hz := hr b t hb (correctedCocycle f q (MonoidHom.id _) y) (fun w => by
      change analyticPull f ((boundedParameter ρ q b).val w) * (1 : AnalyticDual τ) = _
      rw [mul_one])
    change (C.inl k).val.2 y = 1
    rw [hk]
    change (g x.val.1).val.2 b * ((σ u).val.2 y)⁻¹ = 1
    rw [hv,hz,← he,circlePart_toUnits,mul_inv_cancel]

end RealPresentation

set_option maxHeartbeats 1800000 in
/-- Change the kernel of the presentation and descend the torus map, then
    recognize the result as the pushout along the inclusion of real periods. -/
theorem realGroup : RealGroupStatement.{u,v,r,s,w,l} := by
  intro Γ M N Z _ _ _ _ _ _ ρ τ π W _ _ _ q T U G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ A _ _ _ _ X _ _ _ _ c P f p L J D B F V σ hσ h hb hc hp hF hD hB hP ht hs hcont he
  let C := L.fullRow f
  let E := P.extension C σ hσ
  let z := PontryaginDual.map (centralPair f p h)
  let R := changeKernel E hc z
  let i := changeKernelMap E hc z
  have hA : D.inl.range ≤ Subgroup.center A := fun a _ =>
    Subgroup.mem_center_iff.mpr (fun x => mul_comm x a)
  obtain ⟨g,⟨ha,hv,_⟩,_⟩ := realTorus c ρ q L.llc L.ordinary L.lifting D hA hD F hF
  have hg : ∀ a, L.row.rightHom (g a) = D.rightHom a := ha.2.2.1
  obtain ⟨hCl,hC,_⟩ := dualPullbackExact _ _ T (familyIndex f q (MonoidHom.id _))
    (familyLLC f q (MonoidHom.id _) L.llc L.ordinary)
    (family_surjective f q (MonoidHom.id _) L.lifting)
  obtain ⟨hEt,hEh,hEl,_,hE,_⟩ := presentation _ _ _ _ _ _ P C σ hσ hP hC ht hs hcont
  obtain ⟨hRt,hRh,hRl,hr,hR,hi,hi',_⟩ := compactPushoutAt.{_,_,_,_,0} _ _ _ _ E hc hE z
  let b := i.comp (realPresentationMap P f L D σ hσ g hg)
  let k := R.inl.comp (realEmbedding c π)
  have hpb (m : M) : b ((pullbackExtension D P.torus).inl (.ofAdd (Coinvariants.mk ρ m))) =
      k (.ofAdd (Coinvariants.mk π (p m))) := by
    rw [MonoidHom.comp_apply,RealPresentation.image_period σ hσ g hg _ _ (ha.2.1 _),hi']
    apply congrArg R.inl
    exact (realKernel c ρ).2.2.1 π p.toLinearMap p.isIntertwining m
  have hrel (u : U) : ∃ x : Pullback D.rightHom P.torus,
      x.val.2 = P.row.inl u⁻¹ ∧ V.descend x = 1 ∧ b x = 1 := by
    obtain ⟨x,hx,hd,l,hl,hz⟩ := V.image_relation σ hσ g hg h he hv u
    refine ⟨x,hx,hd,?_⟩
    rw [MonoidHom.comp_apply,hl,hi',hz,map_one]
  obtain ⟨j,hj,hk⟩ := V.factor b (hi.comp (RealPresentation.continuous_map σ hσ g hg)) k hp hpb hrel
  have hπ (x : X) : R.rightHom (j x) = B.rightHom x := by
    obtain ⟨y,rfl⟩ := V.quotient.surjective x
    rw [hj,V.projection]
    rfl
  refine ⟨g,hg,hv,hr,j,⟨realPushout B hb R hr hB hR (realKernelMap c π) j
    (realEmbedding_injective c π) hk hπ,hj⟩,?_⟩
  rintro y ⟨_,hy⟩
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨a,rfl⟩ := V.quotient.surjective x
  exact (hy a).trans (hj a).symm

end Langlands.Endoscopy.Cover
