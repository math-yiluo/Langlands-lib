import Langlands.Endoscopy.Weighted.DiagramIntegralWeyl
import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinateProof
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.SimplyConnected.HomLift
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.Endoscopy.Weighted.DiagramIntegralTransportProof

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois.Separable

universe u v

namespace DiagramIntegralWeylProof

section Extension

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- A base-changed torus is smooth. -/
theorem smooth_baseChanged {T : GroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T) :
    Smooth (baseChanged F K T).X.hom := by
  have := hT.smooth
  change Smooth (Limits.pullback.snd T.X.hom _)
  infer_instance

/-- A base-changed affine group scheme is separated. -/
theorem isSeparated_baseChanged {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsSeparated (baseChanged F K G).X.hom := by
  change IsSeparated (Limits.pullback.snd G.X.hom _)
  infer_instance

/-- A geometric conjugation of a torus to itself normalizes the points of the torus. -/
theorem map_conj_range_of_conjugatesTori {M : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ M}
    {x : M.affinePoints (CommAlgCat.of F K)}
    {c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    (hx : GeometricLie.ConjugatesTori K t t x c) :
    (affinePointsTarget T.toGrp t (CommAlgCat.of F K)).range.map (MulAut.conj x).toMonoidHom =
      (affinePointsTarget T.toGrp t (CommAlgCat.of F K)).range := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
    exact ⟨_, DiagramTorsionCoordinate.conjugatesTori_apply hx τ⟩
  · rintro _ ⟨τ, rfl⟩
    refine ⟨_, ⟨diagramExtensionPoints (CommGroupScheme.groupHom c.inv) τ, rfl⟩, ?_⟩
    change x * _ * x⁻¹ = _
    rw [← DiagramTorsionCoordinate.conjugatesTori_apply hx, DiagramTorsionCoordinate.ext_hom_inv]

/-- Points of a composite are obtained in two steps. -/
theorem affinePointsTarget_comp_apply {A B C : GroupScheme (Spec (CommRingCat.of F))}
    (f : A ⟶ B) (g : B ⟶ C) (p : A.affinePoints (CommAlgCat.of F K)) :
    A.affinePointsTarget (f ≫ g) (CommAlgCat.of F K) p =
      B.affinePointsTarget g (CommAlgCat.of F K) (A.affinePointsTarget f (CommAlgCat.of F K) p) := by
  simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

variable [IsSepClosed K]

/-- Over a separably closed field, homomorphisms of base-changed group schemes with smooth
source and separated target are determined by their points over the field. -/
theorem baseChanged_hom_ext {G H : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth (baseChanged F K G).X.hom] [IsSeparated (baseChanged F K H).X.hom]
    {f g : baseChanged F K G ⟶ baseChanged F K H}
    (h : ∀ x, diagramExtensionPoints f x = diagramExtensionPoints g x) : f = g := by
  have : IsReduced (baseChanged F K G).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (baseChanged F K G).X.hom
  have e : f.hom.hom = g.hom.hom := by
    refine Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
      (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed
        K _) fun p => ?_
    have hp := h (baseChangeCoeffEquiv F K G p)
    rw [DiagramTorsionCoordinate.ext_apply, DiagramTorsionCoordinate.ext_apply,
      MulEquiv.symm_apply_apply] at hp
    exact (baseChangeCoeffEquiv F K H).injective hp
  refine hom_ext_points fun U x => ?_
  rw [e]

variable {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))}

/-- A geometric conjugation of tori only depends on the conjugation action of the conjugator
on the points of the source torus. -/
theorem conjugatesTori_of_conj_eq
    [Smooth (baseChanged F K T.toGrp).X.hom] [IsSeparated (baseChanged F K M).X.hom]
    {j : T.toGrp ⟶ M} {j₀ : T'.toGrp ⟶ M} {g g' : M.affinePoints (CommAlgCat.of F K)}
    {c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'}
    (h : GeometricLie.ConjugatesTori K j j₀ g c)
    (e : ∀ x, g' * affinePointsTarget T.toGrp j (CommAlgCat.of F K) x * g'⁻¹ =
      g * affinePointsTarget T.toGrp j (CommAlgCat.of F K) x * g⁻¹) :
    GeometricLie.ConjugatesTori K j j₀ g' c := by
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  have h' : B.map j ≫ ((B.obj M).innerIso (GeometricLie.sectionOver K g)).hom =
      B.map j ≫ ((B.obj M).innerIso (GeometricLie.sectionOver K g')).hom := by
    apply baseChanged_hom_ext
    intro x
    rw [DiagramTorsionCoordinate.ext_comp, DiagramTorsionCoordinate.ext_comp,
      DiagramTorsionCoordinate.ext_baseChange, DiagramTorsionCoordinate.ext_inner,
      DiagramTorsionCoordinate.ext_inner, e]
  exact Eq.trans h h'

/-- A geometric point of a connected reductive group centralizing the points of a maximal
torus lies in that torus. -/
theorem mem_range_of_commute {C : GroupScheme (Spec (CommRingCat.of F))}
    (hC : IsConnectedReductive C) {R : CommGroupScheme (Spec (CommRingCat.of F))}
    {r : R.toGrp ⟶ C} (hr : IsMaximalTorus r)
    [Smooth (baseChanged F K R.toGrp).X.hom] [IsSeparated (baseChanged F K C).X.hom]
    (y : C.affinePoints (CommAlgCat.of F K))
    (hy : ∀ τ, y * affinePointsTarget R.toGrp r (CommAlgCat.of F K) τ * y⁻¹ =
      affinePointsTarget R.toGrp r (CommAlgCat.of F K) τ) :
    y ∈ (affinePointsTarget R.toGrp r (CommAlgCat.of F K)).range := by
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  have hc : B.map r ≫ ((B.obj C).innerIso (GeometricLie.sectionOver K y)).hom = B.map r := by
    apply baseChanged_hom_ext
    intro x
    rw [DiagramTorsionCoordinate.ext_comp, DiagramTorsionCoordinate.ext_baseChange,
      DiagramTorsionCoordinate.ext_inner, hy]
  have hmem := (mem_torusCentralizer_base_iff (T := (CommGroupScheme.baseChange
    (algebraBaseMap F K)).obj R) (B.map r) _).mpr hc
  rw [torusCentralizer_baseChange, maximalTorusCentralizer F C hC R r hr,
    ← SubgroupFunctor.range_baseChangeHom] at hmem
  obtain ⟨z, hz⟩ := hmem
  let z' : GroupScheme.rationalPoints (baseChanged F K R.toGrp) := z
  have hz' : GroupScheme.rationalPoints.map
      ((GroupScheme.baseChange (baseMap F K)).map r) z' = GeometricLie.sectionOver K y := hz
  refine ⟨baseChangeCoeffEquiv F K R.toGrp z', ?_⟩
  rw [← baseChangeCoeffEquiv_map, hz', DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver]

end Extension

/-- A homomorphism from a simply connected group lifts to the simply connected cover of the
derived subgroup of its target. -/
theorem exists_coverLift {k : Type u} [Field k] {C G D E : GroupScheme (Spec (CommRingCat.of k))}
    (hC : IsSimplyConnected C) (f : C ⟶ G) {d : D ⟶ G} {π : E ⟶ D}
    (hc : IsSimplyConnectedDerivedCover d π) : ∃ g : C ⟶ E, g ≫ π ≫ d = f := by
  have hid := hC.isSimplyConnectedDerivedCover_id.isDerivedSubgroup
  let := hc.isSimplyConnectedCover.isSemisimple.isConnectedReductive.isAffineHom
  refine ⟨SimplyConnectedHomLift.liftHom (hid.map hc.isDerivedSubgroup f) π
    hc.isSimplyConnectedCover.isCentralIsogeny hC
    hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    inferInstance, ?_⟩
  rw [← Category.assoc, SimplyConnectedHomLift.liftHom_comp, IsDerivedSubgroup.map_comp,
    Category.id_comp]

section Unramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A homomorphism of integral models carries unramified integral points to unramified
integral points. -/
theorem affinePointsTarget_mem_unramifiedUnit {G H : GroupScheme (Spec (CommRingCat.of F))}
    {L : IntegralModel ↥𝒪[F] F G} {M : IntegralModel ↥𝒪[F] F H} {f : G ⟶ H} (φ : L.Hom M f)
    {x : G.affinePoints (CommAlgCat.of F (SeparableClosure F))} (hx : x ∈ unramifiedUnit L) :
    G.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F)) x ∈ unramifiedUnit M := by
  obtain ⟨c, hc⟩ := (mem_unramifiedUnit_iff L x).mp hx
  refine (mem_unramifiedUnit_iff M _).mpr ⟨c ≫ φ.hom.hom.hom, ?_⟩
  rw [IntegralModel.genericPointMulEquiv_naturality (φ := φ) (p := x), hc, Lie.affineMap_comp_grpHom]

/-- The image of the unramified integral points under a homomorphism of integral models. -/
theorem map_unramifiedUnit_le {G H : GroupScheme (Spec (CommRingCat.of F))}
    {L : IntegralModel ↥𝒪[F] F G} {M : IntegralModel ↥𝒪[F] F H} {f : G ⟶ H} (φ : L.Hom M f) :
    (unramifiedUnit L).map (G.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F))) ≤
      unramifiedUnit M := by
  rintro _ ⟨x, hx, rfl⟩
  exact affinePointsTarget_mem_unramifiedUnit φ hx

/-- The unramified integral points are defined over the maximal unramified extension. -/
theorem unramifiedUnit_le_range {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F G) :
    unramifiedUnit M ≤ (G.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range := by
  rintro _ ⟨y, -, rfl⟩
  exact ⟨_, rfl⟩

/-- Homomorphisms preserve points defined over the maximal unramified extension. -/
theorem affinePointsTarget_mem_range {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    {z : G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (hz : z ∈ (G.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range) :
    G.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F)) z ∈
      (H.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range := by
  obtain ⟨w, rfl⟩ := hz
  exact ⟨G.affinePointsTarget f _ w, DFunLike.congr_fun (affinePointsTarget_naturality G f _) w⟩

end Unramified

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- Every connected reductive group with a reductive model has a simply connected derived
cover with a model cutting out the integral and unramified integral points. -/
theorem nonempty_diagramIntegralCover (hT : DiagramIntegralTransportStatement.{u})
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G) (hM : IsReductive M.group) :
    Nonempty (DiagramIntegralCover M) := by
  obtain ⟨D, C, d, π, hc⟩ := simplyConnectedDerivedCoverExistence F G hG
  obtain ⟨L, hred, hint, hrat, hunr, -⟩ := hT d π hc M hM
  exact ⟨⟨D, C, d, π, hc, L, hred, hint, hrat, hunr⟩⟩

/-- A geometric point normalizing a maximal torus with an intersected model acts on the torus
like an unramified integral point of the simply connected derived cover. -/
theorem exists_unit_conj (hT : DiagramIntegralTransportStatement.{u})
    {H D C : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ H} {π : C ⟶ D}
    (hc : IsSimplyConnectedDerivedCover d π) {M : IntegralModel ↥𝒪[F] F H}
    (hM : IsReductive M.group) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : T.toGrp ⟶ H} (ht : IsMaximalTorus t) {P : IntegralModel ↥𝒪[F] F T.toGrp}
    (hP : IsIntersectedModel t P M) {x : H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (hx : (affinePointsTarget T.toGrp t (CommAlgCat.of F (SeparableClosure F))).range.map
        (MulAut.conj x).toMonoidHom =
      (affinePointsTarget T.toGrp t (CommAlgCat.of F (SeparableClosure F))).range) :
    ∃ h ∈ (unramifiedUnit M).comap
          (C.affinePointsTarget (π ≫ d) (CommAlgCat.of F (SeparableClosure F))) ⊓
        (C.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range,
      ∀ a ∈ (affinePointsTarget T.toGrp t (CommAlgCat.of F (SeparableClosure F))).range,
        C.affinePointsTarget (π ≫ d) (CommAlgCat.of F (SeparableClosure F)) h * a *
            (C.affinePointsTarget (π ≫ d) (CommAlgCat.of F (SeparableClosure F)) h)⁻¹ =
          x * a * x⁻¹ := by
  obtain ⟨L, -, -, -, hL, htor⟩ := hT d π hc M hM
  obtain ⟨e, -⟩ := hP.2.1
  obtain ⟨h, hh, hconj⟩ := (htor T T t t ht ht P P hP.1 ⟨e⟩ hP.1 ⟨e⟩).2 x hx
  rw [hL] at hh
  exact ⟨h, hh, hconj⟩

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε}

/-- The unramified integral representative of the Weyl action at the pinned fixed group. -/
theorem exists_fixed_representative (hT : DiagramIntegralTransportStatement.{u})
    (A : DiagramWeylMove Q) :
    ∃ n ∈ unramifiedUnit D.L, GeometricLie.ConjugatesTori (SeparableClosure F) D.t D.t
      (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) (CommAlgCat.of F (SeparableClosure F)) n)
      A.w := by
  have hCsc := D.cover.isSimplyConnectedCover.isSimplyConnected
  have hCred : IsConnectedReductive D.C := hCsc.isSemisimple.isConnectedReductive
  have := hCred.isAffineHom
  have := D.redG.isAffineHom
  have := isSeparated_baseChanged (K := SeparableClosure F) (G := D.C)
  have := isSeparated_baseChanged (K := SeparableClosure F) (G := D.G)
  have := smooth_baseChanged (K := SeparableClosure F) D.maxR.1
  have := smooth_baseChanged (K := SeparableClosure F) D.maxT.1
  obtain ⟨x, hxR, hxw⟩ := A.fixed
  obtain ⟨h, hh, hconj⟩ := exists_unit_conj hT hCsc.isSimplyConnectedDerivedCover_id D.redL
    D.maxR D.modelR hxR
  set n := D.C.affinePointsTarget (𝟙 D.C ≫ 𝟙 D.C) (CommAlgCat.of F (SeparableClosure F)) h
  have hy : x⁻¹ * n ∈
      (affinePointsTarget D.R.toGrp D.r (CommAlgCat.of F (SeparableClosure F))).range := by
    apply mem_range_of_commute hCred D.maxR
    intro τ
    have e := hconj _ ⟨τ, rfl⟩
    calc x⁻¹ * n * affinePointsTarget D.R.toGrp D.r (CommAlgCat.of F (SeparableClosure F)) τ *
          (x⁻¹ * n)⁻¹ =
        x⁻¹ * (n * affinePointsTarget D.R.toGrp D.r (CommAlgCat.of F (SeparableClosure F)) τ *
          n⁻¹) * x := by group
      _ = _ := by rw [e]; group
  obtain ⟨s, hs⟩ := D.weyl.torus ⟨_, hy, rfl⟩
  refine ⟨n, hh.1, conjugatesTori_of_conj_eq hxw fun τ => ?_⟩
  set ιC := D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) (CommAlgCat.of F (SeparableClosure F))
  set jT := affinePointsTarget D.T.toGrp D.t (CommAlgCat.of F (SeparableClosure F))
  have e1 : ιC n = ιC x * jT s := by
    rw [hs, ← map_mul, mul_inv_cancel_left]
  have e2 : jT s * jT τ * (jT s)⁻¹ = jT τ := by
    rw [← map_mul, ← map_inv, ← map_mul, mul_comm s τ, mul_inv_cancel_right]
  rw [e1]
  calc ιC x * jT s * jT τ * (ιC x * jT s)⁻¹ =
      ιC x * (jT s * jT τ * (jT s)⁻¹) * (ιC x)⁻¹ := by group
    _ = _ := by rw [e2]

/-- The unramified integral representative of the Weyl action at the twisted centralizer. -/
theorem exists_centralizer_representative (hT : DiagramIntegralTransportStatement.{u})
    (A : DiagramWeylMove Q) (N : DiagramIntegralCover Q.point.model) :
    ∃ a ∈ unramifiedUnit N.model,
      Q.normalizesFixed (N.sc.affinePointsTarget (N.p ≫ N.d)
        (CommAlgCat.of F (SeparableClosure F)) a) A.action := by
  have := Q.point.red.isAffineHom
  have := isSeparated_baseChanged (K := SeparableClosure F) (G := Q.point.twist.D)
  have := smooth_baseChanged (K := SeparableClosure F) Q.torus.maximal.1
  obtain ⟨x, hx⟩ := A.centralizer
  obtain ⟨a, ha, hconj⟩ := exists_unit_conj hT N.cover Q.point.intersection.1
    Q.torus.maximal Q.torus.modelD (map_conj_range_of_conjugatesTori hx)
  rw [← N.unramified] at ha
  exact ⟨a, ha, conjugatesTori_of_conj_eq hx fun τ => hconj _ ⟨τ, rfl⟩⟩

/-- The unramified integral representative of the Weyl action at the endoscopic group. -/
theorem exists_endoscopic_representative (hT : DiagramIntegralTransportStatement.{u})
    (A : DiagramWeylMove Q) :
    ∃ m ∈ unramifiedUnit Q.pair.MH, GeometricLie.ConjugatesTori (SeparableClosure F) D.u D.u
      (D.Hsc.affinePointsTarget (D.l ≫ D.j) (CommAlgCat.of F (SeparableClosure F)) m) A.w' := by
  have := D.redH.isAffineHom
  have := isSeparated_baseChanged (K := SeparableClosure F) (G := D.H)
  have := smooth_baseChanged (K := SeparableClosure F) D.maxU.1
  obtain ⟨x, hx⟩ := A.endoscopic
  obtain ⟨m, hm, hconj⟩ := exists_unit_conj hT D.coverH D.redN D.maxU D.modelU
    (map_conj_range_of_conjugatesTori hx)
  rw [← Q.pair.unramifiedH] at hm
  exact ⟨m, hm, conjugatesTori_of_conj_eq hx fun τ => hconj _ ⟨τ, rfl⟩⟩

/-- A lift of the inclusion of the fixed group carries unramified integral points into those of
the model of the ambient cover. -/
theorem integralFirst_of_comp (M : DiagramIntegralCover D.M) {first : D.C ⟶ M.sc}
    (hfirst : first ≫ M.p ≫ M.d = D.p ≫ D.i ≫ D.incl) :
    (unramifiedUnit D.L).map
        (D.C.affinePointsTarget first (CommAlgCat.of F (SeparableClosure F))) ≤
      unramifiedUnit M.model := by
  rintro _ ⟨z, hz, rfl⟩
  rw [M.unramified, Subgroup.mem_inf, Subgroup.mem_comap]
  refine ⟨?_, affinePointsTarget_mem_range first (unramifiedUnit_le_range D.L hz)⟩
  rw [← affinePointsTarget_comp_apply, hfirst]
  exact affinePointsTarget_mem_unramifiedUnit D.integral.some hz

/-- A lift of the inclusion of the twisted centralizer carries unramified integral points into
those of the model of the ambient cover. -/
theorem integralSecond_of_comp (M : DiagramIntegralCover D.M)
    (N : DiagramIntegralCover Q.point.model) {second : N.sc ⟶ M.sc}
    (hsecond : second ≫ M.p ≫ M.d = N.p ≫ N.d ≫ Q.point.twist.i) :
    (unramifiedUnit N.model).map
        (N.sc.affinePointsTarget second (CommAlgCat.of F (SeparableClosure F))) ≤
      unramifiedUnit M.model := by
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, N.unramified, Subgroup.mem_inf, Subgroup.mem_comap] at hz
  rw [M.unramified, Subgroup.mem_inf, Subgroup.mem_comap]
  refine ⟨?_, affinePointsTarget_mem_range second hz.2⟩
  have e2 : second ≫ M.p ≫ M.d = (N.p ≫ N.d) ≫ Q.point.twist.i :=
    hsecond.trans (Category.assoc _ _ _).symm
  rw [← affinePointsTarget_comp_apply, e2, affinePointsTarget_comp_apply]
  obtain ⟨e, -⟩ := Q.point.intersection.2.1
  exact affinePointsTarget_mem_unramifiedUnit e hz.1

end Main

end DiagramIntegralWeylProof

open DiagramIntegralWeylProof in
/-- `DiagramIntegralWeylStatement` follows from `DiagramIntegralTransportStatement`. -/
theorem diagramIntegralWeyl_of_transport (hT : DiagramIntegralTransportStatement.{u}) :
    DiagramIntegralWeylStatement.{u, v} := by
  intro F _ _ _ _ _ D Z X B O ε Q
  refine ⟨nonempty_diagramIntegralCover hT D.redG D.M D.redM,
    nonempty_diagramIntegralCover hT Q.point.red Q.point.model Q.point.intersection.1, ?_⟩
  intro A M N
  obtain ⟨first, hfirst⟩ := exists_coverLift D.cover.isSimplyConnectedCover.isSimplyConnected
    (D.p ≫ D.i ≫ D.incl) M.cover
  obtain ⟨second, hsecond⟩ := exists_coverLift N.cover.isSimplyConnectedCover.isSimplyConnected
    (N.p ≫ N.d ≫ Q.point.twist.i) M.cover
  obtain ⟨n, hn, actsN⟩ := exists_fixed_representative hT A
  obtain ⟨a, ha, actsA⟩ := exists_centralizer_representative hT A N
  obtain ⟨m, hm, actsM⟩ := exists_endoscopic_representative hT A
  exact ⟨⟨first, second, hfirst, hsecond, n, a, m, hn, ha, hm, actsN, actsA, actsM,
    integralFirst_of_comp M hfirst, integralSecond_of_comp M N hsecond⟩⟩

/-- Simply connected derived covers with integral models exist for the ambient group and the
twisted centralizer, and every geometric Weyl move has unramified integral representatives in
the three simply connected groups, with integral lifts of the inclusions. -/
theorem diagramIntegralWeyl : DiagramIntegralWeylStatement.{u, v} :=
  diagramIntegralWeyl_of_transport diagramIntegralTransport

end Langlands.Endoscopy.Weighted
