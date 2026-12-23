import Langlands.Endoscopy.Weighted.CoverAdjointQuotient
import Langlands.Endoscopy.Weighted.CoverInnerAction
import Langlands.Endoscopy.Weighted.DiagramAdjointFace
import Langlands.Endoscopy.Weighted.LiePinnedModel
import Langlands.GroupScheme.IntegralModel.GenericCommutativity
import Langlands.GroupScheme.Reductive.IsogenyTorusRestriction
import Langlands.GroupScheme.Reductive.SimpleFactorPoints
import Langlands.GroupScheme.Torus.CommutativeReductive
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeTorusImageFactorizationProof

/-! # The common integral quotient with prescribed generic pinning -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace RationalLie.CoverLieMotion

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H D G A : GroupScheme (Spec (CommRingCat.of F))}
    {M : LocalFieldIntegralModel F G} {S : LocalFieldIntegralModel F H}
    {d : D ⟶ G} {π : H ⟶ D}

/-- Equip the target of a relative quotient with its generic identification
    and the compatible projections from both integral models. -/
def commonOfQuotient (c : IsSimplyConnectedDerivedCover d π) (j : S.Hom M (π ≫ d))
    (hS : IsReductive S.group) {a : H ⟶ A} (ha : IsAdjointQuotient a)
    {B : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))} [IsAffineHom B.X.hom]
    {q : M.group ⟶ B} (hq : IsRelativeAdjointQuotient q) :
    Σ P : LocalFieldIntegralModel F A, { U : CommonAdjoint j P // (π ≫ d) ≫ U.p = a } := by
  have hc := Weighted.CoverLieMotion.cover_quotient c j hS hq
  let e := Weighted.CoverLieMotion.coverQuotientIso c j hS hq ha
  have : Smooth B.X.hom := hq.isReductive_target.smooth
  let P : LocalFieldIntegralModel F A := { group := B, genericIso := e }
  let p := M.genericIso.inv ≫ (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map q ≫ e.hom
  let v : M.Hom P p := ⟨q, by unfold p; rw [Iso.hom_inv_id_assoc]⟩
  exact ⟨P, ⟨p, v, hq, hc⟩, Weighted.CoverLieMotion.coverQuotientIso_comp c j hS hq ha⟩

/-- Realize the common adjoint model with a specified generic projection
    from the covering group. -/
theorem exists_common (c : IsSimplyConnectedDerivedCover d π) (j : S.Hom M (π ≫ d))
    (hM : IsReductive M.group) (hS : IsReductive S.group) {a : H ⟶ A}
    (ha : IsAdjointQuotient a) :
    ∃ (P : LocalFieldIntegralModel F A) (U : CommonAdjoint j P), (π ≫ d) ≫ U.p = a := by
  obtain ⟨B, q, haff, h⟩ := relativeAdjointQuotientExistence _ M.group hM
  have : IsAffineHom B.X.hom := haff
  obtain ⟨P, U, hu⟩ := commonOfQuotient c j hS ha (h.isRelativeAdjointQuotient hM)
  exact ⟨P, U, hu⟩

end RationalLie.CoverLieMotion

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {N P : DiagramPinned F K}

/-- The maximality of the pinned torus descends from the splitting field. -/
theorem DiagramPinned.maximal_ground (N : DiagramPinned F K) :
    IsMaximalTorus N.pin.inclusion :=
  IsMaximalTorus.of_baseChange (K := K) N.closed_torus N.pin.isMaximalTorus

private theorem torus_identification {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (hU : IsTorus U.toGrp) (i : U.toGrp ⟶ N.group) (hi : IsClosedSubgroup i)
    (t : T.toGrp ⟶ N.pin.torus.toGrp) (ht : IsIsogeny t)
    (f : T.toGrp ⟶ U.toGrp) (hf : f ≫ i = t ≫ N.pin.inclusion) :
    ∃ e : U.toGrp ≅ N.pin.torus.toGrp, i = e.hom ≫ N.pin.inclusion := by
  have : IsFinite t.hom.hom.left := ht.1
  have : Flat t.hom.hom.left := ht.2.1
  have : Surjective t.hom.hom.left := ht.2.2
  have : Mono i.hom.hom := hi.mono_overHom
  have : Mono N.pin.inclusion.hom.hom := N.closed_torus.mono_overHom
  have hle := SimpleFactor.range_le_of_comp_le t N.pin.inclusion i
    (SubgroupFunctor.range_le_of_factor f hf)
  let b := SubgroupFunctor.factorOfRangeLE hle
  have hb : b ≫ i = N.pin.inclusion := SubgroupFunctor.factorOfRangeLE_comp hle
  have : IsIso b := N.maximal_ground.2.2 U i b hU hi hb
  exact ⟨(asIso b).symm, by rw [← hb, Iso.symm_hom, asIso_inv, IsIso.inv_hom_id_assoc]⟩

private theorem generic_factor {R : Type} [CommRing R] [IsDomain R] [Algebra R F]
    [IsFractionRing R F] {G A : GroupScheme (Spec (CommRingCat.of F))}
    {Q : IntegralModel R F G} {H : IntegralModel R F A} {i : G ⟶ A} (j : Q.Hom H i)
    {U : GroupScheme (Spec (CommRingCat.of R))} (f : Q.group ⟶ U) (l : U ⟶ H.group)
    (h : f ≫ l = j.hom) :
    (Q.genericIso.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R F)).map f) ≫
      (GroupScheme.baseChange (Spec.algebraMap R F)).map l ≫ H.genericIso.hom = i := by
  rw [Category.assoc, ← Category.assoc _ _ H.genericIso.hom, ← Functor.map_comp, h,
    j.generic_comm, Iso.inv_hom_id_assoc]

/-- The relative image of an integral torus mapping isogenously onto the
    pinned torus on the generic fibre is a closed model of that torus. -/
theorem LiePinnedModel.of_isogeny [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : LocalFieldIntegralModel F N.group}
    (hH : IsReductive H.group)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (Q : LocalFieldIntegralModel F T.toGrp)
    (hQ : IsReductive Q.group) {i : T.toGrp ⟶ N.group} (j : Q.Hom H i)
    (t : T.toGrp ⟶ N.pin.torus.toGrp) (ht : IsIsogeny t) (he : i = t ≫ N.pin.inclusion) :
    Nonempty (LiePinnedModel N H) := by
  let W : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])) :=
    { X := Q.group.X, comm := Q.isCommMonObj_group }
  have hw := relativeTorus_of_commutative_reductive W hQ
  have : Smooth H.group.X.hom := hH.smooth
  obtain ⟨U, f, l, hu, hl, -, -, -, h⟩ := relativeTorusImageFactorization _ W H.group j.hom
    hw H.affine inferInstance
  let b := Spec.algebraMap ↥𝒪[F] F
  let V := (CommGroupScheme.baseChange b).obj U
  have hV : IsTorus V.toGrp := (hu.baseChange b).isTorus
  have hc : IsClosedSubgroup (H.genericTorusMap U l) := (hl.baseChange b).comp_iso H.genericIso
  have hf : (Q.genericIso.inv ≫ (GroupScheme.baseChange b).map f) ≫ H.genericTorusMap U l =
      t ≫ N.pin.inclusion :=
    (generic_factor j f l h).trans he
  obtain ⟨e, he'⟩ := torus_identification (T := T) (U := V) (N := N) hV _ hc t ht _ hf
  exact ⟨⟨U, hu, l, hl, e, he'⟩⟩

/-- The isogeny on tori is forced by the pinned square. -/
theorem DiagramAdjointMap.isogeny_torus (a : DiagramAdjointMap P N) :
    IsIsogeny (CommGroupScheme.groupHom a.torus) :=
  IsIsogeny.isIsogeny_torusRestriction a.semisimple.isConnectedReductive
    a.adjoint.isSemisimple.isConnectedReductive P.maximal_ground N.maximal_ground
    a.π a.isogeny.isIsogeny a.torus a.square

end Langlands.Endoscopy.Weighted
