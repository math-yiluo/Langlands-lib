import Langlands.Endoscopy.Weighted.DiagramIntegralChamber
import Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerProof
import Langlands.GroupScheme.IntegralModel.GenericCommutativity
import Langlands.GroupScheme.Torus.CommutativeReductive
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Rational.QuasiSplitMaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.TorusCentralizerRegularCocharacter
import Langlands.GroupScheme.Absolute.GeometricBorelBaseChange
import Langlands.GroupScheme.Absolute.RegularCocharacterBorelProof
import Langlands.GroupScheme.Rational.RelativeRootSignInclusionsProof
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Reductive.RegularCocharacterPinning
import Langlands.GroupScheme.Reductive.AbsoluteStarAction

/-! # A chamber through a prescribed maximally split integral torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalDuality Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace DiagramIntegralChamber

variable {F : Type} [Field F]

private theorem split_unramified [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (Q : LocalFieldIntegralModel F T.toGrp) (hQ : IsReductive Q.group) :
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T.toGrp) := by
  have := Q.isCommMonObj_group
  let U : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])) := { toGrp := Q.group }
  have hU : RelativeTorus.IsTorus Q.group := relativeTorus_of_commutative_reductive U hQ
  have hT := IsConnectedReductive.of_iso Q.genericIso.symm (hQ.isConnectedReductive_algebraMap F)
  have hs := (hU.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).isTorus
  obtain ⟨I, hI, j, -, hj⟩ := Q.exists_isIso_genericSplitTorusHom_baseChangeUnramified hT hs
  exact ⟨I, hI, ⟨(asIso (Q.baseChangeUnramified.genericSplitTorusHom j)).symm⟩⟩

/-- Perturb an integral functional in a regular direction, keeping every strict sign. -/
private theorem exists_regular_multiple {J : Type} [Finite J] (x y : J → ℤ)
    (hy : ∀ i, y i ≠ 0) :
    ∃ n : ℕ, ∀ i, y i + n * x i ≠ 0 ∧ (0 ≤ y i + n * x i → 0 ≤ x i) := by
  obtain ⟨m, hm⟩ := (Set.finite_range fun i => (y i).natAbs).bddAbove
  refine ⟨m + 1, fun i => ?_⟩
  have h : (y i).natAbs ≤ m := hm (Set.mem_range_self i)
  have hi := hy i
  push_cast
  rcases lt_trichotomy (x i) 0 with hn | hz | hp
  · have hmul := mul_le_mul_of_nonneg_left (show x i ≤ -1 by omega)
      (show (0 : ℤ) ≤ m + 1 by omega)
    rw [mul_neg_one] at hmul
    omega
  · rw [hz, mul_zero, add_zero]
    exact ⟨hi, fun _ => le_rfl⟩
  · have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ x i by omega)
      (show (0 : ℤ) ≤ m + 1 by omega)
    rw [mul_one] at hmul
    omega

variable {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom D.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ D)

local notation "E" => SeparableClosure F
local notation "s" => algebraBaseMap F (SeparableClosure F)
local notation "bc" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "TE" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange s) T
local notation "push" => cocharacterLattice.baseChange (algebraBaseMap F (SeparableClosure F)) T

local instance : IsAffineHom ((bc).obj D).X.hom :=
  MorphismProperty.baseChange_obj (P := @IsAffineHom) s D.X inferInstance

/-- A regular cocharacter over the separable closure cuts out a geometric Borel over
`F` when it comes from `T`. The weak root inequalities give the required containment. -/
private theorem exists_borel [CharZero F]
    (hD : IsConnectedReductive ((bc).obj D)) (hT : IsSplitTorus (TE).toGrp)
    (ht : IsMaximalTorus (T := TE) ((bc).map t)) (reg ν : cocharacterLattice T)
    (hr : IsRegularCocharacter (T := TE) ((bc).map t) (push reg))
    (hle : ∀ α ∈ roots (T := TE) ((bc).map t),
      0 ≤ latticePairing TE α (push reg) → 0 ≤ latticePairing TE α (push ν)) :
    ∃ (B : GroupScheme (Spec (CommRingCat.of F))) (b : B ⟶ D),
      IsGeometricBorelSubgroup b ∧
      (Dynamic.parabolic (CommGroupScheme.groupHom reg ≫ t)).IsRepresentedBy b ∧
      SubgroupFunctor.range t ≤ SubgroupFunctor.range b ∧
      SubgroupFunctor.range b ≤ Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ t) := by
  let : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  let χ := CommGroupScheme.groupHom reg ≫ t
  let b := Dynamic.Affine.parabolicHom χ
  have hb : (Dynamic.parabolic χ).IsRepresentedBy b :=
    Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hc : IsClosedSubgroup b := Dynamic.Affine.isClosedSubgroup_parabolicHom χ
  refine ⟨_, b, ?_, hb, ?_, ?_⟩
  · have hχ := hb.baseChange s
    simp only [χ, ← Dynamic.parabolic_baseChange, Dynamic.baseChangeCocharacter_comp,
      ← cocharacterLattice.groupHom_baseChange_dynamic] at hχ
    have hBE := (regularCocharacterBorel E _ hD TE ((bc).map t) hT ht).1 (push reg) hr
      _ ((bc).map b) (hc.baseChange s) hχ
    apply IsGeometricBorelSubgroup.of_baseChange (K := E) _ hc
    exact ⟨hBE, IsBorelSubgroup.baseChange_of_bijective _
      IsAlgClosed.algebraMap_bijective_of_isIntegral hBE⟩
  · rw [hb.2]
    exact (range_le_centralizer_groupHom_comp t reg).trans (Dynamic.centralizer_le_parabolic _)
  · obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F E
    let ψ := CommGroupScheme.groupHom ν ≫ t
    have hp := Dynamic.Affine.isRepresentedBy_parabolicHom ψ
    let : Mono (Dynamic.Affine.parabolicHom ψ).hom.hom := hp.1
    rw [hb.2, ← hp.2, ← SubgroupFunctor.baseChange_le_range_iff s, hp.2]
    simp only [χ, ψ, ← Dynamic.parabolic_baseChange, Dynamic.baseChangeCocharacter_comp,
      ← cocharacterLattice.groupHom_baseChange_dynamic]
    apply (relativeRootSignInclusions E _ hD TE ((bc).map t)
      (ht.isMaximalSplitTorus hT) (push reg) (push ν)).1.mpr
    rw [relativeRoots_eq_roots]
    exact hle

end DiagramIntegralChamber

open DiagramIntegralChamber in
/-- The integral maximal torus admits a rational chamber inside the parabolic
of any prescribed rational cocharacter, with ordinary Galois action on the base. -/
theorem diagramIntegralChamber : DiagramIntegralChamberStatement := by
  intro F _ _ _ _ _ D _ _ N hN T t Q ht hQ _
  have hD := IsConnectedReductive.of_iso N.genericIso.symm (hN.isConnectedReductive_algebraMap F)
  have hqs := N.isQuasiSplit_of_reductive_model hD (hN.isConnectedReductive_algebraMap 𝓀[F])
  refine ⟨hqs, split_unramified Q hQ, fun ν => ?_⟩
  obtain ⟨ht, A, a, f, ha, hf⟩ := ht
  let C : TorusCentralizerTorusData a :=
    { torus := T
      inclusion := t
      isTorus := ht.1
      isClosedSubgroup := ht.2.1
      represents := quasiSplitMaximalTorusCentralizer F D hqs T A t a f ht ha hf }
  let K := SeparableClosure F
  let q := algebraBaseMap F K
  let g := GroupScheme.baseChange q
  let TK := (CommGroupScheme.baseChange q).obj T
  let u := cocharacterLattice.baseChange q T
  have hK := connectedReductiveFieldExtensionStatement F K D hD
  have : IsAffineHom (g.obj D).X.hom := hK.isAffineHom
  have hsplit := GaloisPinningData.isSplitTorus_separableClosure T ht.1
  have htK := C.isMaximalTorus_baseChange K
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence K _ hK TK hsplit (g.map t) htK
  -- Move off the walls of ν, preserving the signs on all other roots.
  let y : cocharacterLattice T := C.regularCocharacter ha.1.1
  have hy : IsRegularCocharacter (T := TK) (g.map t) (u y) :=
    C.regularCocharacter_baseChange_isRegular K ha.1.1 hsplit
  have hy' (i : J) : P.root' i (u y) ≠ 0 := by
    have h := hy (P.root i) (hP.2.1 ▸ Set.mem_range_self i)
    rwa [← hP.1] at h
  obtain ⟨n, hn⟩ := exists_regular_multiple (fun i => P.root' i (u ν))
    (fun i => P.root' i (u y)) hy'
  let reg := y + n • ν
  have hsign (i : J) : P.root' i (u reg) ≠ 0 ∧
      (0 ≤ P.root' i (u reg) → 0 ≤ P.root' i (u ν)) := by
    simp only [reg, map_add, map_nsmul, nsmul_eq_mul]
    exact hn i
  have hroot (α) (hα : α ∈ roots (T := TK) (g.map t)) :
      latticePairing TK α (u reg) ≠ 0 ∧
        (0 ≤ latticePairing TK α (u reg) → 0 ≤ latticePairing TK α (u ν)) := by
    rw [← hP.2.1] at hα
    obtain ⟨i, rfl⟩ := hα
    rw [← hP.1]
    exact hsign i
  obtain ⟨B, b, hB, hb, htb, hle⟩ := exists_borel t hK hsplit htK reg ν
    (fun α hα => (hroot α hα).1) (fun α hα => (hroot α hα).2)
  refine ⟨reg, B, b, hB, hb, htb, hle, ?_⟩
  -- Use the prescribed torus itself as the rational torus of the pinning.
  have hr (i : J) : P.root' i (u reg) ≠ 0 := (hsign i).1
  let Δ := IsRootDatumOf.regularCocharacterBase F K (P := P) (u reg) hr
  let d : GaloisPinningData F K D :=
    { torus := T
      inclusion := t
      isConnectedReductive := hK
      isSplitTorus := hsplit
      isMaximalTorus := htK
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := Δ
      pinning := RootPinning.ofSplitMaximalTorus hK hsplit _ htK P hP Δ }
  refine ⟨d, Iso.refl T, Category.id_comp t, fun σ => ?_, ?_⟩
  · refine (d.starAction_eq_galoisAction σ ?_).symm
    intro i
    change i ∈ Δ.support ↔
      (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K t hsplit htK.2.1 hP
        σ).indexEquiv i ∈ Δ.support
    rw [IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus_indexEquiv]
    exact (RootPairing.Base.mem_support_equiv_iff_of_isPos P Δ
      (IsRootDatumOf.galoisRootIndexEquiv F K t hP σ) (characterLattice.galoisEquiv F K T σ)
      (IsRootDatumOf.galoisRootIndexEquiv_root F K t hP σ)
      (IsRootDatumOf.galoisRootIndexEquiv_regularCocharacterBase_isPos F K t hP (u reg) hr
        (fun τ => cocharacterLattice.galoisRepresentation_baseChange F K T τ reg) σ) i).symm
  · intro _ i hi
    change i ∈ Δ.support at hi
    change 0 < P.root' i (u (reg ≫ 𝟙 T)) ∧ 0 ≤ P.root' i (u (ν ≫ 𝟙 T))
    rw [Category.comp_id, Category.comp_id]
    have hpos := (IsRootDatumOf.regularCocharacterBase_isPos F K t hP (u reg) hr i).mp
      (Δ.isPos_of_mem_support hi)
    rw [← hP.1] at hpos
    exact ⟨hpos, (hsign i).2 hpos.le⟩

end Langlands.Endoscopy.Weighted
