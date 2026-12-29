import Langlands.Endoscopy.Weighted.TorsionCoordinates
import Langlands.Endoscopy.Weighted.DiagramEpsilonTorusProof

/-! # A maximal torus of the connected centralizer containing the torsion point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.Weighted.Unramified.TorsionCoordinatesTorus

open GroupScheme CharZeroLocalField Langlands.Geometry.Building LocalGalois.Separable
open GaloisPointComparison GaloisPoint

/-- Endomorphisms of a connected reductive group over an algebraically closed field agree when
they agree on rational points. -/
theorem ext_points {K : Type} [Field K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (hG : IsConnectedReductive G)
    {f g : G ⟶ G} (h : ∀ x, rationalPoints.map f x = rationalPoints.map g x) : f = g := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ G.X.hom
  exact Grp.hom_ext _ _ (hom_ext_rationalPoints h)

section Geometric

variable {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => SeparableClosure F
local notation "A" => CommAlgCat.of F K
local notation "P" => GroupScheme.baseChange (baseMap F K)

/-- Endomorphisms of a connected reductive group over a field of characteristic zero agree when
they agree on points over the separable closure. -/
theorem ext_geometric (hG : IsConnectedReductive G) {f g : G ⟶ G}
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

/-- An endomorphism acting on geometric points by conjugation by `k` becomes, after base
change, the inner automorphism of the corresponding rational point. -/
theorem baseChange_eq_innerIso (hG : IsConnectedReductive G) (k : G.affinePoints A)
    {c : G ⟶ G} (hc : G.affinePointsTarget c A = (MulAut.conj k).toMonoidHom) :
    (P).map c = ((baseChanged F K G).innerIso ((baseChangeCoeffEquiv F K G).symm k)).hom := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  apply ext_points (hG.baseChange_fieldPoint _)
  intro x
  apply (baseChangeCoeffEquiv F K G).injective
  rw [baseChangeCoeffEquiv_map, hc, rationalPoints_map_innerIso]
  change k * _ * k⁻¹ = baseChangeCoeffEquiv F K G (_ * x * _⁻¹)
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]

end Geometric

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "K" => SeparableClosure F
local notation "A" => CommAlgCat.of F (SeparableClosure F)

omit [CharZero F] in
/-- A torus with a reductive integral model splits over the maximal unramified extension. -/
theorem split_unramified {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (Q : LocalFieldIntegralModel F T.toGrp) (hQ : IsReductive Q.group) :
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T.toGrp) := by
  have := Q.isCommMonObj_group
  let U : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])) := { toGrp := Q.group }
  have hU : RelativeTorus.IsTorus Q.group := relativeTorus_of_commutative_reductive U hQ
  have hT := IsConnectedReductive.of_iso Q.genericIso.symm (hQ.isConnectedReductive_algebraMap F)
  have hs := (hU.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).isTorus
  obtain ⟨I, hI, j, -, hj⟩ := Q.exists_isIso_genericSplitTorusHom_baseChangeUnramified hT hs
  exact ⟨I, hI, ⟨(asIso (Q.baseChangeUnramified.genericSplitTorusHom j)).symm⟩⟩

set_option maxHeartbeats 1600000 in
/-- A maximally split maximal torus of a reductive model of the connected fixed group of the
conjugation by a torsion point `eps` is a maximal torus of the ambient group containing `eps`. -/
theorem exists_torus {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsConnectedReductive H)
    (eps : H.affinePoints A) (α : Aut H) (E : GroupScheme (Spec (CommRingCat.of F)))
    (j : E ⟶ H) (htors : DiagramTorsion (residueChar F) eps)
    (hα : H.affinePointsTarget α.asIso.hom A = (MulAut.conj eps).toMonoidHom)
    (hj : IsConnectedFixed α j) (M : IntegralModel ↥𝒪[F] F E) (hM : IsReductive M.group) :
    IsConnectedReductive E ∧
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ E)
      (TN : LocalFieldIntegralModel F T.toGrp),
      IsMaximallySplitMaximalTorus t ∧ IsReductive TN.group ∧ Nonempty (TN.Hom M t) ∧
      IsMaximalTorus (t ≫ j) ∧ eps ∈ (affinePointsTarget T.toGrp (t ≫ j) A).range := by
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : Smooth H.X.hom := hH.smooth
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨n, hn, -, hεn⟩ := htors
  have hcomp (f g : H ⟶ H) (x : H.affinePoints A) :
      H.affinePointsTarget (f ≫ g) A x =
        H.affinePointsTarget g A (H.affinePointsTarget f A x) := by
    simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  have hpow (m : ℕ) :
      H.affinePointsTarget (α ^ m).asIso.hom A = (MulAut.conj (eps ^ m)).toMonoidHom := by
    induction m with
    | zero =>
      refine MonoidHom.ext fun x => ?_
      rw [pow_zero, Aut.one_asIso, Iso.refl_hom, affinePointsTarget_apply, Grp.id_hom_hom,
        Category.comp_id]
      change x = eps ^ 0 * x * (eps ^ 0)⁻¹
      group
    | succ m ih =>
      refine MonoidHom.ext fun x => ?_
      rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, hcomp, ih, hα]
      change eps ^ m * (eps * x * eps⁻¹) * (eps ^ m)⁻¹ = eps ^ (m + 1) * x * (eps ^ (m + 1))⁻¹
      group
  have hαn : α ^ n = 1 := by
    apply Aut.ext
    apply Iso.ext
    rw [Aut.one_asIso, Iso.refl_hom]
    apply ext_geometric hH
    refine MonoidHom.ext fun x => ?_
    rw [hpow n, affinePointsTarget_apply, Grp.id_hom_hom, Category.comp_id]
    change eps ^ n * x * (eps ^ n)⁻¹ = x
    rw [hεn]
    group
  have hcP := baseChange_eq_innerIso hH eps hα
  have hE : IsConnectedReductive E :=
    FixedTorusCentralizer.isConnectedReductive_of_isConnectedFixed hH α hn hαn hj
  have : IsAffineHom E.X.hom := hE.isAffineHom
  have hic : j ≫ α.asIso.hom = j := FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed hj
  have hjmono : Mono j.hom.hom.left := by
    obtain ⟨-, C₀, f₀, j₀, hrep₀, hopen₀, rfl⟩ := hj
    have : Mono f₀.hom.hom := hrep₀.1
    have : Mono f₀.hom.hom.left := (Over.forget _).map_mono f₀.hom.hom
    change Mono (j₀.hom.hom.left ≫ f₀.hom.hom.left)
    infer_instance
  have hjsep : IsSeparated j.hom.hom.left := by
    have : IsSeparated (j.hom.hom.left ≫ H.X.hom) := by
      rw [Over.w]
      infer_instance
    exact IsSeparated.of_comp _ H.X.hom
  -- A maximally split maximal torus of the reductive model.
  obtain ⟨T, t, TN, hms, hTN, hTNM⟩ := reductiveModelTorus F E M hM
  refine ⟨hE, T, t, TN, hms, hTN, hTNM, ?_⟩
  -- The centralizer of the torus in the ambient group.
  obtain ⟨C, cC, hCmax, hCrep⟩ := fixedTorusCentralizer F H hH α n hn hαn E j hj T t hms.1
  have : Surjective (baseMap F (SeparableClosure F)) :=
    (fieldExtension_fpqc F (SeparableClosure F)).1
  have : Flat (baseMap F (SeparableClosure F)) :=
    (fieldExtension_fpqc F (SeparableClosure F)).2.1
  have : QuasiCompact (baseMap F (SeparableClosure F)) :=
    (fieldExtension_fpqc F (SeparableClosure F)).2.2
  have hg : (baseChangeCoeffEquiv F (SeparableClosure F) H).symm eps ∈
      (torusCentralizer (T := (CommGroupScheme.baseChange
        (baseMap F (SeparableClosure F))).obj T)
        ((GroupScheme.baseChange (baseMap F (SeparableClosure F))).map (t ≫ j))).carrier
        (Over.mk (𝟙 _)) := by
    rw [mem_torusCentralizer_base_iff, ← hcP, ← Functor.map_comp, Category.assoc, hic]
  have hCrepK : (torusCentralizer (T := (CommGroupScheme.baseChange
      (baseMap F (SeparableClosure F))).obj T)
      ((GroupScheme.baseChange (baseMap F (SeparableClosure F))).map (t ≫ j))).IsRepresentedBy
      ((GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC) := by
    rw [torusCentralizer_baseChange]
    exact hCrep.baseChange _
  rw [← hCrepK.2, SubgroupFunctor.mem_range] at hg
  obtain ⟨y₀, hy₀⟩ := hg
  -- The centralizer is fixed by `α`, hence lies in the connected fixed group.
  have hcα : cC ≫ α.asIso.hom = cC := by
    have h1 := IntegralModel.innerIso_hom_comp_rational
      ((GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC) y₀
    rw [rationalPoints.map_apply, hy₀] at h1
    have h2 : (((GroupScheme.baseChange (baseMap F (SeparableClosure F))).obj C.toGrp).innerIso
        y₀).hom = 𝟙 _ :=
      FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm
        ((CommGroupScheme.baseChange (baseMap F (SeparableClosure F))).obj C) y₀
    have he : (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map
        (cC ≫ α.asIso.hom) =
        (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC := by
      calc (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map (cC ≫ α.asIso.hom)
          = (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC ≫
              (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map α.asIso.hom :=
            Functor.map_comp _ _ _
        _ = (GroupScheme.baseChange (baseMap F (SeparableClosure F))).map cC ≫
              ((baseChanged F (SeparableClosure F) H).innerIso
                ((baseChangeCoeffEquiv F (SeparableClosure F) H).symm eps)).hom := by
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
  obtain ⟨c', hc'⟩ := FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed hj cC hcα
  have hc'cl : IsClosedSubgroup c' := by
    have : IsClosedImmersion (c'.hom.hom.left ≫ j.hom.hom.left) := by
      have h : IsClosedImmersion cC.hom.hom.left := hCmax.2.1
      rw [← hc'] at h
      exact h
    exact IsClosedImmersion.of_comp c'.hom.hom.left j.hom.hom.left
  -- The torus is its own centralizer.
  let s := hCrep.factorHom (t ≫ j) (range_le_torusCentralizer (t ≫ j))
  have hs : s ≫ cC = t ≫ j := hCrep.factorHom_comp _ _
  have hsc' : s ≫ c' = t := by
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    have h' := congrArg (fun q : T.toGrp ⟶ H => q.hom.hom.left) (show (s ≫ c') ≫ j = t ≫ j by
      rw [Category.assoc, hc', hs])
    exact (cancel_mono j.hom.hom.left).mp h'
  have : IsIso s := hms.1.2.2 C c' s hCmax.1 hc'cl hsc'
  have hmax : IsMaximalTorus (t ≫ j) := by
    rw [← hs]
    exact IsMaximalTorus.iso_comp (asIso s) hCmax
  refine ⟨hmax, ?_⟩
  -- The point of the torus mapping to `eps`.
  have hy : affinePointsTarget C.toGrp cC A
      (baseChangeCoeffEquiv F (SeparableClosure F) C.toGrp y₀) = eps := by
    rw [← baseChangeCoeffEquiv_map F (SeparableClosure F) cC y₀, rationalPoints.map_apply, hy₀]
    exact MulEquiv.apply_symm_apply _ _
  refine ⟨affinePointsTarget C.toGrp (inv s) A
      (baseChangeCoeffEquiv F (SeparableClosure F) C.toGrp y₀), ?_⟩
  rw [affinePointsTarget_apply] at hy
  rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom,
    ← hs, IsIso.inv_hom_id_assoc]
  exact hy

end Langlands.Endoscopy.Weighted.Unramified.TorsionCoordinatesTorus
