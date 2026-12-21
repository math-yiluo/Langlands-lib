import Langlands.Endoscopy.Weighted.UnramifiedTwistAlignmentProof
import Langlands.Endoscopy.Weighted.UnramifiedTwistComparison
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.Endoscopy.Weighted.IntegralFixedProof
import Langlands.Endoscopy.Weighted.TransportedTwistProof
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.GaloisPointTower
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothHomExtensionProof
import Langlands.GroupScheme.Torus.FrobeniusConjugate

/-! # Integral comparison by descent of the corrected conjugation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison LocalGalois.Separable CharZeroLocalField

universe u v

namespace UnramifiedTwistComparison

private theorem conj_eq_of_central {L : Type*} [Group L] {a b : L}
    (h : a⁻¹ * b ∈ Subgroup.center L) (x : L) :
    MulAut.conj a x = MulAut.conj b x := by
  have hx := Subgroup.mem_center_iff.mp h x
  change a * x * a⁻¹ = b * x * b⁻¹
  calc
    _ = a * (x * (a⁻¹ * b)) * b⁻¹ := by group
    _ = _ := by rw [hx]; group

private theorem ext_points {K : Type u} [Field K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (hG : IsConnectedReductive G)
    {f g : G ⟶ G} (h : ∀ x, rationalPoints.map f x = rationalPoints.map g x) : f = g := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ G.X.hom
  exact Grp.hom_ext _ _ (hom_ext_rationalPoints h)

section Geometric

variable {F : Type u} [Field F] [CharZero F]
  {G D H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => SeparableClosure F
local notation "A" => CommAlgCat.of F K
local notation "P" => GroupScheme.baseChange (baseMap F K)

private theorem ext_geometric (hG : IsConnectedReductive G) {f g : G ⟶ G}
    (h : G.affinePointsTarget f A = G.affinePointsTarget g A) : f = g := by
  have : Surjective (baseMap F K) := (fieldExtension_fpqc F K).1
  have : Flat (baseMap F K) := (fieldExtension_fpqc F K).2.1
  have : QuasiCompact (baseMap F K) := (fieldExtension_fpqc F K).2.2
  have he : (P).map f = (P).map g := by
    apply ext_points (hG.baseChange_fieldPoint _)
    intro x
    apply (baseChangeCoeffEquiv F K G).injective
    rw [baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_map, h]
  apply Grp.hom_ext
  apply (Over.pullback (baseMap F K)).map_injective
  exact congrArg (fun a => a.hom.hom) he

private theorem descend_inner (hG : IsConnectedReductive G) (k : G.affinePoints A)
    (hz : ∀ σ : K ≃ₐ[F] K, (σ • k)⁻¹ * k ∈ Subgroup.center _) :
    ∃ c : G ≅ G, G.affinePointsTarget c.hom A = (MulAut.conj k).toMonoidHom := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  let E := baseChangeCoeffEquiv F K G
  let t := E.symm k
  let e := (baseChanged F K G).innerIso t
  have ht : E t = k := E.apply_symm_apply _
  have hcompat (σ : K ≃ₐ[F] K) :
      (GroupScheme.baseChange (galoisBaseMap F K σ)).map e.hom ≫
          (descentBaseChangeIso (baseMap F K) (galoisBaseMap F K σ)
            (galoisBaseMap_over F K σ) G).hom =
        (descentBaseChangeIso (baseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) G).hom ≫ e.hom := by
    let s := descentBasePoint (baseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) G t
    have hs : E s = σ • k := by
      rw [← ht]
      apply Over.OverMorphism.ext
      change (baseChangeCoeffEquiv F K G s).left = galoisBaseMap F K σ ≫
        (baseChangeCoeffEquiv F K G t).left
      rw [baseChangeCoeffEquiv_left, baseChangeCoeffEquiv_left]
      exact descentBasePoint_fst _ _ _ _ _
    have he : ((baseChanged F K G).innerIso s).hom = e.hom := by
      apply ext_points (hG.baseChange_fieldPoint _)
      intro x
      apply E.injective
      dsimp only [e]
      rw [rationalPoints_map_innerIso, rationalPoints_map_innerIso]
      change E (s * x * s⁻¹) = E (t * x * t⁻¹)
      simp only [map_mul, map_inv, hs, ht]
      exact conj_eq_of_central (hz σ) (E x)
    exact (descentBasePoint_innerIso (baseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) G t).trans (congrArg (fun f => _ ≫ f) he)
  refine ⟨Descent.GaloisHom.iso e.hom hcompat, ?_⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := (baseChangeCoeffEquiv F K G).surjective x
  rw [← baseChangeCoeffEquiv_map, Descent.GaloisHom.baseChange_iso_hom]
  dsimp only [e]
  rw [rationalPoints_map_innerIso]
  change E (t * a * t⁻¹) = k * E a * k⁻¹
  rw [map_mul, map_mul, map_inv, ht]

private theorem range_le (hD : IsConnectedReductive D) {i : D ⟶ G} {j : H ⟶ G}
    (hj : IsClosedSubgroup j)
    (h : (D.affinePointsTarget i A).range ≤ (H.affinePointsTarget j A).range) :
    SubgroupFunctor.range i ≤ SubgroupFunctor.range j := by
  have : Surjective (baseMap F K) := (fieldExtension_fpqc F K).1
  have : Flat (baseMap F K) := (fieldExtension_fpqc F K).2.1
  have : QuasiCompact (baseMap F K) := (fieldExtension_fpqc F K).2.2
  have : Mono j.hom.hom := hj.mono_overHom
  have : Smooth (baseChanged F K D).X.hom := (hD.baseChange_fieldPoint _).smooth
  have : IsReduced (baseChanged F K D).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (baseChanged F K D).X.hom
  apply SubgroupFunctor.le_range_of_baseChange_le (baseMap F K) j
  rw [← SubgroupFunctor.range_baseChangeHom, ← SubgroupFunctor.range_baseChangeHom]
  apply SubgroupFunctor.range_le_of_algClosed_points (hj.baseChange _)
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := h (show D.affinePointsTarget i A (baseChangeCoeffEquiv F K D x) ∈
    (D.affinePointsTarget i A).range from ⟨_, rfl⟩)
  obtain ⟨a, rfl⟩ := (baseChangeCoeffEquiv F K H).surjective z
  refine ⟨a, ?_⟩
  change rationalPoints.map ((P).map j) a = rationalPoints.map ((P).map i) x
  apply (baseChangeCoeffEquiv F K G).injective
  exact (baseChangeCoeffEquiv_map F K j a).trans
    (hz.trans (baseChangeCoeffEquiv_map F K i x).symm)

private theorem restrict_iso (hD : IsConnectedReductive D) (hH : IsConnectedReductive H)
    {i : D ⟶ G} {j : H ⟶ G} (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (c : G ≅ G) (h : (H.affinePointsTarget j A).range =
      (D.affinePointsTarget i A).range.map (G.affinePointsTarget c.hom A)) :
    ∃ q : D ≅ H, q.hom ≫ j = i ≫ c.hom := by
  have hr : (H.affinePointsTarget j A).range = (D.affinePointsTarget (i ≫ c.hom) A).range := by
    rw [h, ← MonoidHom.range_comp]
    have he : (G.affinePointsTarget c.hom A).comp (D.affinePointsTarget i A) =
        D.affinePointsTarget (i ≫ c.hom) A := by
      ext x
      simp only [MonoidHom.comp_apply, affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
    rw [he]
  have hi' := hi.comp_iso c
  have h₁ : (SubgroupFunctor.range j).IsRepresentedBy (i ≫ c.hom) :=
    ⟨hi'.mono_overHom, le_antisymm (range_le hD hj hr.ge) (range_le hH hi' hr.le)⟩
  have h₂ : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨hj.mono_overHom, rfl⟩
  exact ⟨h₁.isoOfIsRepresentedBy h₂, h₁.isoOfIsRepresentedBy_hom_comp h₂⟩

end Geometric

section Integral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => SeparableClosure F
local notation "A" => CommAlgCat.of F K

private theorem extend_hom [IsAffine H.X.left]
    (M : IntegralModel ↥𝒪[F] F G) (N : IntegralModel ↥𝒪[F] F H)
    (hM : IsReductive M.group) (f : G ⟶ H)
    (hf : ∀ x ∈ unramifiedUnit M, G.affinePointsTarget f A x ∈ unramifiedUnit N) :
    Nonempty (M.Hom N f) := by
  apply IntegralModel.unramifiedSmoothHomExtension F G H f M N hM.smooth
  intro x hx
  let L := inertiaFixedField F
  obtain ⟨y, hy, he⟩ := hf _ ⟨x, hx, rfl⟩
  suffices y = rationalPoints.map ((GroupScheme.baseChange (baseMap F L)).map f) x from
    this ▸ hy
  apply (baseChangeCoeffEquiv F L H).injective
  apply GaloisPoint.relativeExtend_injective F L K H
  rw [baseChangeCoeffEquiv_map]
  exact he.trans (DFunLike.congr_fun
    (G.affinePointsTarget_naturality f (CommAlgCat.ofHom L.val)) _).symm

private theorem extend_iso (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (M : IntegralModel ↥𝒪[F] F G) (N : IntegralModel ↥𝒪[F] F H)
    (hM : IsReductive M.group) (hN : IsReductive N.group) (c : G ≅ H)
    (hc : ∀ x, G.affinePointsTarget c.hom A x ∈ unramifiedUnit N ↔ x ∈ unramifiedUnit M) :
    Nonempty (M.Iso N c) ∧ (unramifiedUnit M).map (G.affinePointsTarget c.hom A) =
      unramifiedUnit N := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have hr (x) : G.affinePointsTarget c.hom A (H.affinePointsTarget c.inv A x) = x := by
    rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc,
      ← Grp.comp_hom_hom, c.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have hinv (x) (hx : x ∈ unramifiedUnit N) : H.affinePointsTarget c.inv A x ∈ unramifiedUnit M :=
    (hc _).mp (by rw [hr]; exact hx)
  obtain ⟨φ⟩ := extend_hom M N hM c.hom fun x => (hc x).mpr
  obtain ⟨ψ⟩ := extend_hom N M hN c.inv hinv
  refine ⟨⟨IntegralModel.Iso.ofHoms φ ψ⟩, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hc x).mpr hx
  · exact fun x hx => ⟨_, hinv x hx, hr x⟩

variable [CharZero F]

private theorem intersected_at (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G) (hM : IsReductive M.group)
    (hb : letI : IsAffineHom G.X.hom := hG.isAffineHom; WaldspurgerGroupBound F G)
    {X : Type v} {B : TwistedSpace (G.affinePoints A) X} (T : HyperspecialTwistData M B)
    (k : G.affinePoints A) (hk : k ∈ twistLocus (K ≃ₐ[F] K) ⊤ T.I)
    (hu : B.conj k⁻¹ T.base ∈ T.unit)
    (δ : Aut G) (hδ : (B.ad (B.conj k⁻¹ T.base)).toMonoidHom =
      G.affinePointsTarget δ.asIso.hom A) (j : H ⟶ G) (hj : IsConnectedFixed δ j) :
    IsClosedSubgroup j ∧ IsConnectedReductive H ∧
      (H.affinePointsTarget j A).range = T.N.map (MulAut.conj k).toMonoidHom ∧
      ∃ P : IntegralModel ↥𝒪[F] F H, IsIntersectedModel j P M := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨δ', hp, hd, hext, -, hfixed⟩ := (transportedTwist F G hG M hM hb T k hk).2
  have he : δ' = δ := Aut.ext (Iso.ext (ext_geometric hG (hd.symm.trans hδ)))
  subst δ'
  obtain ⟨hcl, hH, hr, -⟩ := hfixed H j hj
  obtain ⟨P, e, hP, he, hrational⟩ :=
    (integralFixed F G hG M hM hb δ T.m T.pos T.tame hp (hext hu) H j hj).1
  exact ⟨hcl, hH, hr, P, hP, ⟨e, he⟩, hrational, unramifiedUnit_eq_comap M P e he⟩

private theorem restricted_units {D : GroupScheme (Spec (CommRingCat.of F))}
    {i : D ⟶ G} {j : H ⟶ G} {M : IntegralModel ↥𝒪[F] F G}
    {N : IntegralModel ↥𝒪[F] F D} {P : IntegralModel ↥𝒪[F] F H}
    (hN : IsIntersectedModel i N M) (hP : IsIntersectedModel j P M)
    (c : G ≅ G) (hc : ∀ x, G.affinePointsTarget c.hom A x ∈ unramifiedUnit M ↔
      x ∈ unramifiedUnit M) (q : D ≅ H) (hq : q.hom ≫ j = i ≫ c.hom) :
    ∀ x, D.affinePointsTarget q.hom A x ∈ unramifiedUnit P ↔ x ∈ unramifiedUnit N := by
  intro x
  rw [hN.2.2.2, hP.2.2.2, Subgroup.mem_comap, Subgroup.mem_comap]
  have he : H.affinePointsTarget j A (D.affinePointsTarget q.hom A x) =
      G.affinePointsTarget c.hom A (D.affinePointsTarget i A x) := by
    simp only [affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom, hq]
  rw [he, hc]

end Integral

end UnramifiedTwistComparison

open UnramifiedTwistComparison

set_option maxHeartbeats 800000 in
private theorem comparison_of_alignment (align : UnramifiedTwistAlignmentStatement.{u, v}) :
    UnramifiedTwistComparisonStatement.{u, v} := by
  intro F _ _ _ _ _ G hG M hM
  have : IsAffineHom G.X.hom := hG.isAffineHom
  intro hb Γ A X B T hbase y hy hu δ hδ H j hj
  obtain ⟨d, hd, hk, htarget, hz⟩ := align F G hG M hM hb T hbase y hy hu
  let k := y * d
  change B.conj k⁻¹ T.base = _ at htarget
  refine ⟨d, hd, hk, htarget, hz, ?_⟩
  obtain ⟨c, hc⟩ := descend_inner hG k fun σ => (hz σ).1
  have hck (x) : G.affinePointsTarget c.hom A x ∈ unramifiedUnit M ↔ x ∈ unramifiedUnit M := by
    rw [hc]
    change k * x * k⁻¹ ∈ unramifiedUnit M ↔ _
    rw [Subgroup.mul_mem_cancel_right _ (Subgroup.inv_mem _ hk), Subgroup.mul_mem_cancel_left _ hk]
  obtain ⟨hcM, -⟩ := extend_iso hG hG M M hM hM c hck
  have h1 : (1 : G.affinePoints A) ∈ twistLocus Γ ⊤ T.I :=
    ⟨Subgroup.one_mem _, fun σ => by rw [smul_one, inv_one, one_mul]; exact T.I.one_mem⟩
  have hone : B.conj (1 : G.affinePoints A)⁻¹ T.base = T.base := by
    rw [inv_one, TwistedSpace.conj, inv_one, B.one_left, B.right_one]
  obtain ⟨hi, hD, -, N, hN⟩ := intersected_at hG M hM hb T 1 h1 (hone.symm ▸ hbase)
    T.α (by rw [hone]; exact T.action) T.i T.neutral
  have hloc : k ∈ twistLocus Γ ⊤ T.I :=
    ⟨Subgroup.mem_top _, fun σ => (le_sup_left : twistCenter (B.ad T.base).toMonoidHom ≤
      T.I) (hz σ)⟩
  obtain ⟨hjc, hH, hr, P, hP⟩ := intersected_at hG M hM hb T k hloc
    (htarget.symm ▸ hu) δ (by rw [htarget]; exact hδ) j hj
  obtain ⟨q, hq⟩ := restrict_iso hD hH hi hjc c (by rw [hc]; exact hr)
  obtain ⟨⟨e⟩, he⟩ := extend_iso hD hH N P hN.1 hP.1 q (restricted_units hN hP c hck q hq)
  exact ⟨c, q, hc, hcM, hq, N, P, hN, hP, ⟨e⟩, e.map_integralPoints, he⟩

/-- The corrected conjugation identifies the intersected models and their
rational and maximal-unramified integral subgroups. -/
theorem unramifiedTwistComparison : UnramifiedTwistComparisonStatement.{u, v} :=
  comparison_of_alignment unramifiedTwistAlignment

end Langlands.Endoscopy.Weighted
