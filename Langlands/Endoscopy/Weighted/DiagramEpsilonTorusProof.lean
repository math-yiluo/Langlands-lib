import Langlands.Endoscopy.Weighted.DiagramEpsilonTorus
import Langlands.Endoscopy.Weighted.UnramifiedTwistComparisonProof
import Langlands.Endoscopy.Weighted.IntegralFixedReductionProof
import Langlands.Endoscopy.Weighted.FixedTorusCentralizerProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.Endoscopy.Weighted.ShiftCentralizer
import Langlands.Endoscopy.Weighted.DiagramIntegralChamberProof
import Langlands.Geometry.Building.ReductiveModelTorusProof
import Langlands.Geometry.Building.TameDescent.FiniteFixedReductiveProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.IntegralModel.SchematicClosure
import Langlands.GroupScheme.IntegralModel.SmoothIntersection
import Langlands.GroupScheme.IntegralModel.InnerSemilinearCoefficientRecovery
import Langlands.GroupScheme.FiniteOrderStableTorusReduction

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.Geometry.Building LocalGalois.Separable
open GaloisPointComparison

universe u

namespace DiagramEpsilonTorus

private theorem inv_mul_mem_center {L : Type*} [Group L] {a b : L}
    (h : a * b⁻¹ ∈ Subgroup.center L) : a⁻¹ * b ∈ Subgroup.center L := by
  have h' : b * a⁻¹ ∈ Subgroup.center L := by
    simpa only [mul_inv_rev, inv_inv] using Subgroup.inv_mem _ h
  have hc := Subgroup.mem_center_iff.mp h' a
  have he : a⁻¹ * b = a⁻¹ * (b * a⁻¹) * a := by group
  rw [he, mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
  exact h'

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

private theorem cancel_closed {S : Scheme} {K H G : GroupScheme S} {i : H ⟶ G}
    (hi : IsClosedSubgroup i) {f g : K ⟶ H} (h : f ≫ i = g ≫ i) : f = g := by
  have : IsClosedImmersion i.hom.hom.left := hi
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  have h' := congrArg (fun q : K ⟶ G => q.hom.hom.left) h
  exact (cancel_mono i.hom.hom.left).mp h'

section Geometric

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}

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
    (hz : ∀ σ : K ≃ₐ[F] K, (σ • k) * k⁻¹ ∈ Subgroup.center _) :
    ∃ c : G ≅ G, G.affinePointsTarget c.hom A = (MulAut.conj k).toMonoidHom ∧
      (P).map c.hom = ((baseChanged F K G).innerIso
        ((baseChangeCoeffEquiv F K G).symm k)).hom := by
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
      exact conj_eq_of_central (inv_mul_mem_center (hz σ)) (E x)
    exact (descentBasePoint_innerIso (baseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) G t).trans (congrArg (fun f => _ ≫ f) he)
  refine ⟨Descent.GaloisHom.iso e.hom hcompat, ?_, Descent.GaloisHom.baseChange_iso_hom _ _⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := (baseChangeCoeffEquiv F K G).surjective x
  rw [← baseChangeCoeffEquiv_map, Descent.GaloisHom.baseChange_iso_hom]
  dsimp only [e]
  rw [rationalPoints_map_innerIso]
  change E (t * a * t⁻¹) = k * E a * k⁻¹
  rw [map_mul, map_mul, map_inv, ht]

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

private theorem split_unramified {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (Q : LocalFieldIntegralModel F T.toGrp) (hQ : IsReductive Q.group) :
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T.toGrp) := by
  have := Q.isCommMonObj_group
  let U : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])) := { toGrp := Q.group }
  have hU : RelativeTorus.IsTorus Q.group := relativeTorus_of_commutative_reductive U hQ
  have hT := IsConnectedReductive.of_iso Q.genericIso.symm (hQ.isConnectedReductive_algebraMap F)
  have hs := (hU.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).isTorus
  obtain ⟨I, hI, j, -, hj⟩ := Q.exists_isIso_genericSplitTorusHom_baseChangeUnramified hT hs
  exact ⟨I, hI, ⟨(asIso (Q.baseChangeUnramified.genericSplitTorusHom j)).symm⟩⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
private theorem reductiveModelTorus_closed (N : LocalFieldIntegralModel F G)
    (hN : IsReductive N.group) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G)
      (TN : LocalFieldIntegralModel F T.toGrp),
      IsMaximallySplitMaximalTorus t ∧ IsReductive TN.group ∧
        ∃ e : TN.Hom N t, IsClosedSubgroup e.hom := by
  let R := ↥𝒪[F]
  let : HenselianLocalRing R := BruhatTits.IntegralModels.henselianLocalRing_integer
  have : Finite (IsLocalRing.ResidueField R) := inferInstanceAs (Finite 𝓀[F])
  let 𝒢 := N.group
  let : Smooth 𝒢.X.hom := hN.smooth
  obtain ⟨⟨_, B, i, hi⟩, -⟩ := henselianFiniteResidueQuasiSplit R 𝒢 hN
  have hP := hi.isRelativeParabolicSubgroup
  let : Smooth B.X.hom := hP.smooth
  let : IsAffineHom B.X.hom := hP.isAffineHom
  let k := IsLocalRing.ResidueField R
  let c : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) := Spec.algebraMap R k
  let Bk := (GroupScheme.baseChange c).obj B
  let : IsAffineHom Bk.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd B.X.hom c))
  let : LocallyOfFiniteType Bk.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd B.X.hom c))
  obtain ⟨T₀, i₀, hi₀, -⟩ := exists_isMaximallySplitMaximalTorus Bk
  let L := HenselianTorusLifting.liftData IsLocalRing.residue_surjective B i₀ hi₀.2.1
    (IsTorus.relativeTorus hi₀.1)
  let 𝒯 : CommGroupScheme (Spec (CommRingCat.of R)) :=
    RelativeTorus.IsTorus.commGroupScheme L.relativeTorus
  let t₀ : 𝒯.toGrp ⟶ B := L.inclusion
  have hres : IsMaximalTorus (T := (CommGroupScheme.baseChange c).obj 𝒯)
      ((GroupScheme.baseChange c).map t₀) := by
    change IsMaximalTorus (T := (CommGroupScheme.baseChange c).obj 𝒯)
      ((GroupScheme.baseChange c).map L.inclusion)
    rw [L.residue_comm]
    exact IsMaximalTorus.iso_comp (T' := (CommGroupScheme.baseChange c).obj 𝒯)
      L.residueIso hi₀
  have h₀B := isMaximalTorus_closedPointFibre_of_residue t₀ L.closed hres
  have h₀ : IsMaximalTorus
      (T := (CommGroupScheme.baseChange
        ((Spec (CommRingCat.of R)).fromSpecResidueField (IsLocalRing.closedPoint R))).obj 𝒯)
      ((GroupScheme.baseChange
        ((Spec (CommRingCat.of R)).fromSpecResidueField (IsLocalRing.closedPoint R))).map
          (t₀ ≫ i)) := by
    rw [Functor.map_comp]
    exact h₀B.comp_parabolic _ (hP.residueFiber _)
      (hN.isConnectedReductive_residueFiber _)
  have hcl : IsClosedSubgroup (t₀ ≫ i) :=
    L.closed.comp (relativeParabolicClosed _ 𝒢 B i hN hP)
  have hopen := hN.isOpen_maximalTorusLocus (T := 𝒯) L.relativeTorus (t₀ ≫ i) hcl
  have hfib : IsFibrewiseMaximalTorus (t₀ ≫ i) := fun s =>
    (IsLocalRing.specializes_closedPoint (R := R) s).mem_open hopen h₀
  let g : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of R) := Spec.algebraMap R F
  have hmaxF : IsMaximalTorus (T := (CommGroupScheme.baseChange g).obj 𝒯)
      ((GroupScheme.baseChange g).map (t₀ ≫ i)) := hfib.fieldPoint g
  have hBorelF : IsGeometricBorelSubgroup ((GroupScheme.baseChange g).map i) :=
    hi.fieldPoint hN g
  have hGF : IsConnectedReductive ((GroupScheme.baseChange g).obj 𝒢) :=
    hN.isConnectedReductive_baseChange g
  have hms : IsMaximallySplitMaximalTorus (T := (CommGroupScheme.baseChange g).obj 𝒯)
      ((GroupScheme.baseChange g).map (t₀ ≫ i)) :=
    isMaximallySplitMaximalTorus_of_factor_geometricBorel hGF hBorelF hmaxF
      ((GroupScheme.baseChange g).map t₀) (Functor.map_comp _ _ _).symm
  have h𝒯smooth : Smooth 𝒯.toGrp.X.hom :=
    RelativeTorus.IsTorus.smooth_of_isLocalRing L.relativeTorus
  have h𝒯affine : IsAffineHom L.torus.X.hom := by
    let : IsClosedImmersion L.inclusion.hom.hom.left := L.closed
    rw [← Over.w L.inclusion.hom.hom]
    infer_instance
  let TN : LocalFieldIntegralModel F ((CommGroupScheme.baseChange g).obj 𝒯).toGrp :=
    { group := 𝒯.toGrp
      affine := h𝒯affine
      flat := inferInstance
      finiteType := inferInstance
      genericIso := Iso.refl _ }
  refine ⟨(CommGroupScheme.baseChange g).obj 𝒯,
    (GroupScheme.baseChange g).map (t₀ ≫ i) ≫ N.genericIso.hom, TN,
    hms.comp_iso N.genericIso, relativeTorusReductive _ _ L.relativeTorus,
    ⟨t₀ ≫ i, ?_⟩, hcl⟩
  change _ = 𝟙 _ ≫ _
  rw [Category.id_comp]

end Integral

end DiagramEpsilonTorus

open DiagramEpsilonTorus

set_option maxHeartbeats 1600000 in
/-- **An integral maximal torus for the endoscopic torsion point.** Conjugation by `ε`
descends to an automorphism `α` of `H` of finite prime-to-`p` order which extends to the
integral model. A maximally split integral torus of the neutral fixed group of `α` is
maximal in `H`, and `ε` is one of its unramified integral torsion points. -/
theorem diagramEpsilonTorus : DiagramEpsilonTorusStatement.{u} := by
  intro F _ _ _ _ _ H hH M hM A Γ ε hε htors hz
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : Smooth H.X.hom := hH.smooth
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨n, hn, hcop, hεn⟩ := htors
  -- The descended conjugation.
  obtain ⟨c, hc, hcP⟩ := descend_inner hH ε hz
  let α : Aut H := Aut.of c
  have hα : α.asIso = c := rfl
  have hcomp (f g : H ⟶ H) (x : H.affinePoints A) :
      H.affinePointsTarget (f ≫ g) A x =
        H.affinePointsTarget g A (H.affinePointsTarget f A x) := by
    simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  have hpow (m : ℕ) :
      H.affinePointsTarget (α ^ m).asIso.hom A = (MulAut.conj (ε ^ m)).toMonoidHom := by
    induction m with
    | zero =>
      refine MonoidHom.ext fun x => ?_
      rw [pow_zero, Aut.one_asIso, Iso.refl_hom, affinePointsTarget_apply, Grp.id_hom_hom,
        Category.comp_id]
      change x = ε ^ 0 * x * (ε ^ 0)⁻¹
      group
    | succ m ih =>
      refine MonoidHom.ext fun x => ?_
      rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, hα, hcomp, ih, hc]
      change ε ^ m * (ε * x * ε⁻¹) * (ε ^ m)⁻¹ = ε ^ (m + 1) * x * (ε ^ (m + 1))⁻¹
      group
  have hαn : α ^ n = 1 := by
    apply Aut.ext
    apply Iso.ext
    rw [Aut.one_asIso, Iso.refl_hom]
    apply ext_geometric hH
    refine MonoidHom.ext fun x => ?_
    rw [hpow n, affinePointsTarget_apply, Grp.id_hom_hom, Category.comp_id]
    change ε ^ n * x * (ε ^ n)⁻¹ = x
    rw [hεn]
    group
  -- Its integral extension.
  have hck (x : H.affinePoints A) :
      H.affinePointsTarget c.hom A x ∈ unramifiedUnit M ↔ x ∈ unramifiedUnit M := by
    rw [hc]
    change ε * x * ε⁻¹ ∈ unramifiedUnit M ↔ _
    rw [Subgroup.mul_mem_cancel_right _ (Subgroup.inv_mem _ hε),
      Subgroup.mul_mem_cancel_left _ hε]
  have hr (x : H.affinePoints A) :
      H.affinePointsTarget c.hom A (H.affinePointsTarget c.inv A x) = x := by
    rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc,
      ← Grp.comp_hom_hom, c.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  obtain ⟨φ⟩ := extend_hom M M hM c.hom fun x hx => (hck x).mpr hx
  obtain ⟨ψ⟩ := extend_hom M M hM c.inv fun x hx => (hck _).mp (by rw [hr]; exact hx)
  have hφ : IsIso φ.hom :=
    inferInstanceAs (IsIso (IntegralModel.Iso.ofHoms φ ψ : M.Iso M c).iso.hom)
  -- The neutral fixed group and its intersected model.
  obtain ⟨H', j, hrep, hjcl, hsm, haff⟩ := exists_smooth_fixed α.asIso
  let D := identityComponent H'
  let i : D ⟶ H := identityComponentι H' ≫ j
  have hi : IsConnectedFixed α i :=
    ⟨inferInstance, H', j, identityComponentι H', hrep, inferInstance, rfl⟩
  have hD : IsConnectedReductive D :=
    FixedTorusCentralizer.isConnectedReductive_of_isConnectedFixed hH α hn hαn hi
  have hicl : IsClosedSubgroup i :=
    (IdentityComponent.isClosedSubgroup_identityComponentι H').comp hjcl
  have hic : i ≫ c.hom = i := FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed hi
  obtain ⟨N, e, hN, hecl, hNpts⟩ := exists_reductive_neutralFixedModel finiteFixedReductive
    M hM α n hn (isUnit_natCast_of_coprime_residueChar hcop) hαn φ hφ i hi
  have hNM : IsIntersectedModel i N M := ⟨hN, ⟨e, hecl⟩, hNpts, unramifiedUnit_eq_comap M N e hecl⟩
  -- A maximally split integral torus of the neutral fixed group.
  obtain ⟨T, t, Q, hms, hQ, et, hetcl⟩ := reductiveModelTorus_closed N hN
  have hQN : IsIntersectedModel t Q N :=
    ⟨hQ, ⟨et, hetcl⟩, et.integralPoints_eq_comap hetcl, unramifiedUnit_eq_comap N Q et hetcl⟩
  have hticl : IsClosedSubgroup (et.comp e).hom := hetcl.comp hecl
  have hQM : IsIntersectedModel (t ≫ i) Q M :=
    ⟨hQ, ⟨et.comp e, hticl⟩, (et.comp e).integralPoints_eq_comap hticl,
      unramifiedUnit_eq_comap M Q (et.comp e) hticl⟩
  -- The centralizer of the torus in the ambient group.
  obtain ⟨C, cC, hCmax, hCrep⟩ := fixedTorusCentralizer F H hH α n hn hαn D i hi T t hms.1
  have : Surjective (baseMap F (SeparableClosure F)) :=
    (fieldExtension_fpqc F (SeparableClosure F)).1
  have : Flat (baseMap F (SeparableClosure F)) :=
    (fieldExtension_fpqc F (SeparableClosure F)).2.1
  have : QuasiCompact (baseMap F (SeparableClosure F)) :=
    (fieldExtension_fpqc F (SeparableClosure F)).2.2
  have hg : (baseChangeCoeffEquiv F (SeparableClosure F) H).symm ε ∈
      (torusCentralizer (T := (CommGroupScheme.baseChange
        (baseMap F (SeparableClosure F))).obj T)
        ((GroupScheme.baseChange (baseMap F (SeparableClosure F))).map (t ≫ i))).carrier
        (Over.mk (𝟙 _)) := by
    rw [mem_torusCentralizer_base_iff, ← hcP, ← Functor.map_comp, Category.assoc, hic]
  have hCrepK : (torusCentralizer (T := (CommGroupScheme.baseChange
      (baseMap F (SeparableClosure F))).obj T)
      ((GroupScheme.baseChange (baseMap F (SeparableClosure F))).map (t ≫ i))).IsRepresentedBy
      ((GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC) := by
    rw [torusCentralizer_baseChange]
    exact hCrep.baseChange _
  rw [← hCrepK.2, SubgroupFunctor.mem_range] at hg
  obtain ⟨y₀, hy₀⟩ := hg
  -- The centralizer is fixed by `α`, hence lies in the neutral fixed group.
  have hcα : cC ≫ c.hom = cC := by
    have h1 := IntegralModel.innerIso_hom_comp_rational
      ((GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC) y₀
    rw [rationalPoints.map_apply, hy₀] at h1
    have h2 : (((GroupScheme.baseChange (baseMap F (SeparableClosure F))).obj C.toGrp).innerIso
        y₀).hom = 𝟙 _ :=
      FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm
        ((CommGroupScheme.baseChange (baseMap F (SeparableClosure F))).obj C) y₀
    have he : (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map (cC ≫ c.hom) =
        (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC := by
      calc (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map (cC ≫ c.hom)
          = (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC ≫
              (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map c.hom :=
            Functor.map_comp _ _ _
        _ = (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC ≫
              ((baseChanged F (SeparableClosure F) H).innerIso
                ((baseChangeCoeffEquiv F (SeparableClosure F) H).symm ε)).hom := by
            rw [hcP]
        _ = (((GroupScheme.baseChange (baseMap F (SeparableClosure F))).obj C.toGrp).innerIso
              y₀).hom ≫ (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC :=
            h1.symm
        _ = (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC := by
            rw [h2, Category.id_comp]
    apply Grp.hom_ext
    apply (Over.pullback (baseMap F (SeparableClosure F))).map_injective
    exact congrArg (fun a => a.hom.hom) he
  have : ConnectedSpace C.toGrp.X.left := hCmax.1.connectedSpace
  obtain ⟨c', hc'⟩ := FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed hi cC hcα
  have hc'cl : IsClosedSubgroup c' := by
    apply IsClosedSubgroup.of_comp hicl
    rw [hc']
    exact hCmax.2.1
  -- The torus is its own centralizer.
  let s := hCrep.factorHom (t ≫ i) (range_le_torusCentralizer (t ≫ i))
  have hs : s ≫ cC = t ≫ i := hCrep.factorHom_comp _ _
  have hsc' : s ≫ c' = t := by
    apply cancel_closed hicl
    rw [Category.assoc, hc', hs]
  have : IsIso s := hms.1.2.2 C c' s hCmax.1 hc'cl hsc'
  have hmax : IsMaximalTorus (t ≫ i) := by
    rw [← hs]
    exact IsMaximalTorus.iso_comp (asIso s) hCmax
  -- The point of the torus mapping to `ε`.
  have hy : affinePointsTarget C.toGrp cC A
      (baseChangeCoeffEquiv F (SeparableClosure F) C.toGrp y₀) = ε := by
    rw [← baseChangeCoeffEquiv_map F (SeparableClosure F) cC y₀, rationalPoints.map_apply, hy₀]
    exact MulEquiv.apply_symm_apply _ _
  have hb : affinePointsTarget T.toGrp (t ≫ i) A (affinePointsTarget C.toGrp (inv s) A
      (baseChangeCoeffEquiv F (SeparableClosure F) C.toGrp y₀)) = ε := by
    rw [affinePointsTarget_apply] at hy
    rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom,
      ← hs, IsIso.inv_hom_id_assoc]
    exact hy
  have hinj : Function.Injective (affinePointsTarget T.toGrp (t ≫ i) A) := by
    intro x y hxy
    rw [affinePointsTarget_apply, affinePointsTarget_apply] at hxy
    have : Mono (t ≫ i).hom.hom := hmax.2.1.mono_overHom
    exact (cancel_mono _).mp hxy
  refine ⟨α, fun x => ?_, ⟨φ, hφ⟩, ⟨n, hn, hcop, hαn⟩, D, i, N, hi, hD, hNM, T, t, Q, hms, hmax,
    hQN, hQM, split_unramified Q hQ, _, ?_, ⟨n, hn, hcop, ?_⟩, hb⟩
  · change H.affinePointsTarget c.hom A x = _
    rw [hc]
    rfl
  · rw [hQM.2.2.2, Subgroup.mem_comap, hb]
    exact hε
  · apply hinj
    rw [map_pow, hb, hεn, map_one]

end Langlands.Endoscopy.Weighted
