import Langlands.Endoscopy.Cover.MaximalTorus
import Langlands.Endoscopy.Cover.TorusDescentProof
import Langlands.Endoscopy.Cover.PresentationProof

/-! # The lift from the ordinary preimage diagram -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v r s

namespace PreimageTorus
variable {Γ M N A B Z : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  [AddCommGroup N] [AddCommGroup A] [AddCommGroup B] [AddCommGroup Z]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  {α : Representation ℤ Γ A} {β : Representation ℤ Γ B} {π : Representation ℤ Γ Z}
  {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
  {T U R S G : Type r} {H : Type s} [CommGroup T] [CommGroup U] [CommGroup R] [CommGroup S]
  [Group G] [Group H] [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace R]
  [TopologicalSpace S] [TopologicalSpace H]
  {P : TorusPresentation U H G T} {d : S →* G}
  {f : Representation.IntertwiningMap τ ρ} {c : Representation.IntertwiningMap ρ π}
  {p : Representation.IntertwiningMap β π} {L : TorusInput ρ q T} {J : TorusInput τ q U}
  {V : TorusInput α q R} {I : TorusInput β q S}
  (D : PreimageTorus P d f c p L J V I)
  (σ : U →* FamilyCover f q (MonoidHom.id _) L.llc L.ordinary)
  (hσ : (L.fullRow f).rightHom.comp σ = P.torusMap)
  (h : ∀ n, c (f n) = 0)

private abbrev throughT := (toFamily f q (MonoidHom.id _) L.llc L.ordinary).comp
  (L.lift V D.xt D.t D.natural_t)

private theorem throughS_trivial (y : J.Total) :
    I.lift V D.xr D.r D.natural_r (V.lift J D.xi D.i D.natural_i y) = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · have hm : D.i y.val.1 ∈ D.r.toMonoidHom.ker := by rw [D.exact]; exact ⟨_,rfl⟩
    exact hm
  apply PontryaginDual.ext
  intro a
  change y.val.2 (boundedPull D.xi q (boundedPull D.xr q a)) = 1
  suffices boundedPull D.xi q (boundedPull D.xr q a) = 1 by rw [this,map_one]
  apply (BoundedPairs.rep τ q).injective
  apply Subtype.ext
  apply Prod.ext
  · apply (TwoCocycle.rep τ).injective
    apply Subtype.ext
    funext δ
    apply MonoidHom.ext
    intro n
    change TwoCocycle.eval β (negativeDifferential β q a) δ (.ofAdd (D.xr (D.xi n.toAdd))) = 1
    rw [D.zero,show Multiplicative.ofAdd (0 : B) = 1 from rfl,map_one]
  apply ContinuousMap.ext
  intro w
  apply (AnalyticDual.character τ).injective
  apply MonoidHom.ext
  intro n
  change AnalyticDual.character β ((BoundedPairs.rep β q a).val.2 w)
    (.ofAdd (D.xr (D.xi n.toAdd))) = 1
  rw [D.zero,show Multiplicative.ofAdd (0 : B) = 1 from rfl,map_one]

private theorem throughT_central (y : J.Total) (z : TwoCocycle π) (a : BoundedPairs ρ q)
    (ha : negativeDifferential ρ q a = adjointCocycle c z)
    (he : ∀ u x, Circle.toUnits ((σ u).val.2 x) = J.llc (correctedCocycle f q (MonoidHom.id _) x) u) :
    let b : FamilyPairs f q (MonoidHom.id _) := ⟨(a,centralPair f c h z),ha⟩
    (D.throughT (V.lift J D.xi D.i D.natural_i y)).val.2 b = (σ y.val.1).val.2 b := by
  intro b
  let k : (negativeDifferential τ q).ker := ⟨boundedPull D.xi q (boundedPull D.xt q a), by
    change adjointCocycle D.xi (adjointCocycle D.xt (negativeDifferential ρ q a)) = 1
    rw [ha]
    apply (TwoCocycle.rep τ).injective
    apply Subtype.ext
    funext δ
    apply MonoidHom.ext
    intro n
    change TwoCocycle.eval π z δ (.ofAdd (c (D.xt (D.xi n.toAdd)))) = 1
    rw [D.sc,h,show Multiplicative.ofAdd (0 : Z) = 1 from rfl,map_one]⟩
  have heq : correctedCocycle f q (MonoidHom.id _) b = kernelCocycle τ q k := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    let l := (BoundedPairs.rep ρ q a).val.2 w
    change analyticPull f l * (1 : AnalyticDual τ) = analyticPull D.xi (analyticPull D.xt l)
    rw [mul_one]
    apply (AnalyticDual.character τ).injective
    apply MonoidHom.ext
    intro n
    change AnalyticDual.character ρ l (.ofAdd (f n.toAdd)) =
      AnalyticDual.character ρ l (.ofAdd (D.xt (D.xi n.toAdd)))
    rw [D.sc]
  refine (y.property k).trans ?_
  have hv := he y.val.1 b
  rw [heq] at hv
  exact Circle.ext (congrArg Units.val hv.symm)

private abbrev aux := pullbackLift (L.fullRow f).rightHom P.torus D.throughT.toMonoidHom
  (D.j.toMonoidHom.comp V.row.rightHom) (MonoidHom.ext fun x => D.projection (V.row.rightHom x))

private theorem continuous_lift : Continuous (preimageLift P d f c p L J V I D σ hσ) := by
  have hq : Continuous (P.quotientMap (L.fullRow f) σ hσ) := QuotientGroup.continuous_mk
  have hr : Continuous V.row.rightHom := continuous_fst.comp continuous_subtype_val
  have ha : Continuous D.aux := (D.throughT.continuous.prodMk (D.j.continuous.comp hr)).subtype_mk _
  exact hq.comp ha

private theorem lift_inl (k : PontryaginDual (TwoCocycle α)) :
    preimageLift P d f c p L J V I D σ hσ (V.row.inl k) =
    (P.extension (L.fullRow f) σ hσ).inl
      (familyKernelMap f (MonoidHom.id _) (torusKernelHom D.xt k)) := by
  apply congrArg (P.quotientMap (L.fullRow f) σ hσ)
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    refine Prod.ext (map_one D.t) ?_
    apply PontryaginDual.ext
    intro x
    exact congrArg (torusKernelHom D.xt k) x.property
  · exact map_one D.j

private theorem kernel_square (k : PontryaginDual (TwoCocycle α)) :
    PontryaginDual.map (centralPair f c h)
        (familyKernelMap f (MonoidHom.id _) (torusKernelHom D.xt k)) =
      torusKernelHom p (torusKernelHom D.xr k) := by
  apply PontryaginDual.ext
  intro z
  apply congrArg k
  apply (TwoCocycle.rep α).injective
  apply Subtype.ext
  funext δ
  apply MonoidHom.ext
  intro a
  change TwoCocycle.eval π z δ (.ofAdd (c (D.xt a.toAdd))) =
    TwoCocycle.eval π z δ (.ofAdd (p (D.xr a.toAdd)))
  rw [D.square]

set_option maxHeartbeats 800000 in
private theorem lift_relation (y : J.Total)
    (he : ∀ u x, Circle.toUnits ((σ u).val.2 x) = J.llc (correctedCocycle f q (MonoidHom.id _) x) u) :
    ∃ k, preimageLift P d f c p L J V I D σ hσ (V.lift J D.xi D.i D.natural_i y) =
      (P.extension (L.fullRow f) σ hσ).inl k ∧ PontryaginDual.map (centralPair f c h) k = 1 := by
  let x := V.lift J D.xi D.i D.natural_i y
  let u := y.val.1
  let F := L.fullRow f
  have hm : D.throughT x * (σ u)⁻¹ ∈ F.inl.range := by
    rw [F.range_inl_eq_ker_rightHom,MonoidHom.mem_ker,map_mul,map_inv]
    change D.t (D.i u) * (F.rightHom (σ u))⁻¹ = 1
    rw [D.projection,D.relation,map_inv,map_inv,
      show F.rightHom (σ u) = (P.torus (P.row.inl u))⁻¹ from DFunLike.congr_fun hσ u,
      mul_inv_cancel]
  obtain ⟨k,hk⟩ := hm
  refine ⟨k,?_,?_⟩
  · let j := P.quotientMap F σ hσ
    have h1 : j (P.relation F σ hσ u) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
    change j (D.aux x) = j ((pullbackExtension F P.torus).inl k)
    refine (mul_one (j (D.aux x))).symm.trans ?_
    refine (congrArg (j (D.aux x) * ·) h1.symm).trans ?_
    refine (map_mul j (D.aux x) (P.relation F σ hσ u)).symm.trans ?_
    apply congrArg j
    apply Subtype.ext
    apply Prod.ext
    · exact hk.symm
    · change D.j (D.i u) * P.row.inl u = 1
      rw [D.relation,map_inv,inv_mul_cancel]
  · apply PontryaginDual.ext
    intro z
    obtain ⟨a,ha⟩ := L.lifting (adjointCocycle c z)
    let b : FamilyPairs f q (MonoidHom.id _) := ⟨(a,centralPair f c h z),ha⟩
    change (F.inl k).val.2 b = 1
    rw [hk]
    change (D.throughT x).val.2 b * ((σ u).val.2 b)⁻¹ = 1
    rw [show (D.throughT x).val.2 b = (σ u).val.2 b from D.throughT_central σ h y z a ha he,
      mul_inv_cancel]

end PreimageTorus

set_option maxHeartbeats 1800000 in
/-- The auxiliary maps give the unique cartesian lift with the prescribed formula. -/
theorem maximalTorus : MaximalTorusStatement.{u,v,r,s} := by
  intro Γ M N A B Z _ _ _ _ _ _ _ ρ τ α β π W _ _ q T U R S G H _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ P d f c p L J V I D σ hσ h hc hP ht hs hcont he
  let F := L.fullRow f
  let E := P.extension F σ hσ
  let z := PontryaginDual.map (centralPair f c h)
  let κ := torusKernelHom p
  obtain ⟨hFl,hF,_⟩ := dualPullbackExact _ _ T (familyIndex f q (MonoidHom.id _))
    (familyLLC f q (MonoidHom.id _) L.llc L.ordinary)
    (family_surjective f q (MonoidHom.id _) L.lifting)
  obtain ⟨hEt,hEh,hEl,_,hE,_⟩ := presentation _ _ _ _ _ _ P F σ hσ hP hF ht hs hcont
  obtain ⟨hIl,hI,_⟩ := dualPullbackExact _ _ S (negativeDifferential β q)
    (unitaryCorrespondence β q I.llc I.ordinary) I.lifting
  obtain ⟨hVl,hV,_⟩ := dualPullbackExact _ _ R (negativeDifferential α q)
    (unitaryCorrespondence α q V.llc V.ordinary) V.lifting
  obtain ⟨hXt,hXh,_,hXc,hX,hi,hi',_⟩ := compactPushoutAt.{_,_,_,_,0} _ _ _ _ E hc hE z
  obtain ⟨hYt,hYh,_,hYc,hY,hj,hj',_⟩ := compactPushoutAt.{_,_,_,_,0} _ _ _ _ I.row I.central hI κ
  let i := changeKernelMap E hc z
  let j := changeKernelMap I.row I.central κ
  let v := I.lift V D.xr D.r D.natural_r
  let w := preimageLift P d f c p L J V I D σ hσ
  let a : V.Total →ₜ* CentralPushout I.row I.central (kernelToCenter κ) :=
    ⟨j.comp v.toMonoidHom,hj.comp v.continuous⟩
  let b : V.Total →ₜ* CentralPushout E hc (kernelToCenter z) :=
    ⟨i.comp w,hi.comp (D.continuous_lift σ hσ)⟩
  let m := κ.comp (torusKernelHom D.xr)
  have ha : Over V.row (I.groupRow p) m.toMonoidHom D.r.toMonoidHom a.toMonoidHom := by
    refine ⟨?_,fun x => rfl⟩
    intro k
    have hki : v (V.row.inl k) = I.row.inl (torusKernelHom D.xr k) :=
      Subtype.ext (Prod.ext (map_one D.r) rfl)
    exact (congrArg j hki).trans (hj' _)
  have hb : Over V.row (changeKernel E hc z) m.toMonoidHom (d.comp D.r.toMonoidHom)
      b.toMonoidHom := by
    refine ⟨?_,fun x => D.inclusion (V.row.rightHom x)⟩
    intro k
    exact (congrArg i (D.lift_inl σ hσ k)).trans ((hi' _).trans
      (congrArg (changeKernel E hc z).inl (D.kernel_square h k)))
  have hag : AgreeOverKernel V.row (I.groupRow p) (changeKernel E hc z) D.r.toMonoidHom
      a.toMonoidHom b.toMonoidHom := by
    intro t ht
    obtain ⟨u,rfl⟩ := (show t ∈ D.i.toMonoidHom.range from D.exact ▸ (show t ∈ D.r.toMonoidHom.ker from ht))
    obtain ⟨y,hy⟩ := J.row.rightHom_surjective u
    refine ⟨V.lift J D.xi D.i D.natural_i y,1,congrArg D.i hy,?_,?_⟩
    · exact (congrArg j (D.throughS_trivial y)).trans ((map_one j).trans (map_one (I.groupRow p).inl).symm)
    · obtain ⟨k,hk,hz⟩ := D.lift_relation σ hσ h y he
      exact (congrArg i hk).trans ((hi' k).trans (congrArg (changeKernel E hc z).inl hz))
  exact torusDescentAt _ _ _ _ _ _ _ _ V.row (I.groupRow p) (changeKernel E hc z) V.central
    hYc hXc hV hY hX m D.r.toMonoidHom D.quotient d a b ha hb hag

end Langlands.Endoscopy.Cover
