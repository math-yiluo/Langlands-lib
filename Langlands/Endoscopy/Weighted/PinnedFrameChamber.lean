import Langlands.Endoscopy.Weighted.PinnedFrameAdjoint
import Langlands.Endoscopy.Weighted.PinnedShiftInertia
import Langlands.Endoscopy.Weighted.ToralLeviModel
import Langlands.Endoscopy.Weighted.DiagramFixedSubtorusProof
import Langlands.GroupScheme.IntegralModel.TorusCentralizerTorusModelProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup

/-! # The integral chamber of the smaller Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie LocalDuality LocalGalois LocalGalois.Separable
  Langlands.Geometry.Building
open scoped GroupScheme.Lie.FieldLie RationalLie
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A closed integral Levi with a chamber on the prescribed torus. -/
structure IntegralLeviChamber (M : LocalFieldIntegralModel F G)
    (Q : LocalFieldIntegralModel F T.toGrp) (j : H ⟶ G) (t : T.toGrp ⟶ H) where
  model : LocalFieldIntegralModel F H
  levi : IsIntersectedModel j model M
  torus : IsIntersectedModel t Q model
  maximal : IsMaximallySplitMaximalTorus t
  pin : GaloisPinningData F (SeparableClosure F) H
  e : T ≅ pin.torus
  square : CommGroupScheme.groupHom e.hom ≫ pin.inclusion = t
  rational : ∀ σ, pin.galoisAction σ = (pinningStar pin σ).val

namespace IntegralLeviChamber
variable {M : LocalFieldIntegralModel F G} {Q : LocalFieldIntegralModel F T.toGrp}
  {j : H ⟶ G} {t : T.toGrp ⟶ H}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] in
theorem maximal_of_comp (hj : IsClosedSubgroup j) (ht : IsMaximallySplitMaximalTorus (t ≫ j)) :
    IsMaximallySplitMaximalTorus t := by
  obtain ⟨hm, A, a, f, ha, hf⟩ := ht
  refine ⟨IsMaximalTorus.of_comp hj hm, A, f ≫ t, f, IsMaximalSplitTorus.of_comp hj ?_, rfl⟩
  rwa [Category.assoc, hf]

/-- Extend a direction defining the Levi through the torus model. Its
integral centralizer cuts out the Levi and contains the same torus model. -/
theorem exists_chamber (hM : IsReductive M.group) (hQ : IsReductive Q.group)
    (z : Q.Hom M (t ≫ j)) (ht : IsMaximallySplitMaximalTorus (t ≫ j))
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ G}
    (ha : IsSplitTorus A.toGrp) (hj : (torusCentralizer a).IsRepresentedBy j) :
    Nonempty (IntegralLeviChamber M Q j t) := by
  have hG := IsConnectedReductive.of_iso M.genericIso.symm (hM.isConnectedReductive_algebraMap F)
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  have hclosed := ha.isClosedSubgroup_torusCentralizer a hj
  have hmax := maximal_of_comp hclosed ht
  let u := hj.factorHom a (range_le_torusCentralizer a)
  have hu : u ≫ j = a := hj.factorHom_comp _ _
  obtain ⟨b, hb⟩ := exists_factor_maximalTorus_of_isRepresentedBy_torusCentralizer hG
    (t ≫ j) ht.1 j t rfl u (by rw [hu]; exact hj)
  obtain ⟨ν, hν⟩ := ha.exists_cocharacter_centralizer_eq a
  have : IsCommMonObj Q.group.X := Q.isCommMonObj_group
  let Qc : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])) := { toGrp := Q.group }
  obtain ⟨τ, hτ⟩ := IntegralModel.torusModelCocharacter F T.toGrp Q
    (relativeTorus_of_commutative_reductive Qc hQ) (CommGroupScheme.groupHom ν ≫ b)
  let χ := τ ≫ z.hom
  have hχ : Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ ≫ M.genericIso.hom =
      CommGroupScheme.groupHom ν ≫ a := by
    rw [show χ = τ ≫ z.hom from rfl, Dynamic.baseChangeCocharacter_comp, Category.assoc,
      z.generic_comm, ← Category.assoc, hτ, Category.assoc, hb, hu]
  have hrep : (Dynamic.centralizer
      (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ ≫ M.genericIso.hom)).IsRepresentedBy j :=
    by rw [hχ, hν]; exact hj
  have hgen : SubgroupFunctor.range (j ≫ M.genericIso.inv) =
      Dynamic.centralizer (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ) :=
    (hrep.comp_iso M.genericIso.symm).2.trans
      (Dynamic.centralizer_eq_comap_of_iso _ M.genericIso).symm
  have : Smooth M.group.X.hom := hM.smooth
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let N := IntegralModel.DynamicCentralizer.model M χ j hclosed hgen
  let φ := IntegralModel.DynamicCentralizer.inclusion M χ j hclosed hgen
  have hφ := IntegralModel.DynamicCentralizer.isClosedSubgroup_inclusion M χ j hclosed hgen
  have hr : (Dynamic.centralizer χ).IsRepresentedBy φ.hom :=
    Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hN : IsReductive N.group := by
    rw [← torusCentralizer_gm_eq_dynamicCentralizer] at hr
    exact isReductive_splitTorusCentralizer_overRing χ isSplitTorus_gm _ hr hM hφ
      (Dynamic.smooth_affineCentralizer_overRing χ inferInstance)
  have hz := (IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus hM ht.1 hQ z).1
  obtain ⟨c, hc⟩ := DiagramFixedSubtorusProof.closed_lift (f := t) φ hφ z hz rfl
  obtain ⟨-, -, h⟩ := diagramIntegralChamber N hN T t Q hmax hQ ⟨c⟩
  obtain ⟨-, -, -, -, -, -, -, d, e, he, hch, -⟩ := h 0
  exact ⟨N, DiagramFixedSubtorusProof.intersected hN φ hφ,
    DiagramFixedSubtorusProof.intersected hQ c hc, hmax, d, e, he, hch⟩

variable (C : IntegralLeviChamber M Q j t)

def lower : DiagramPinned F (SeparableClosure F) := ⟨H, C.pin⟩

theorem chamber : C.lower.RationalChamber := C.rational

theorem inverse : C.lower.pin.inclusion = CommGroupScheme.groupHom C.e.inv ≫ t := by
  have h := congrArg (fun x => CommGroupScheme.groupHom C.e.inv ≫ x) C.square
  rw [← Category.assoc,
    show CommGroupScheme.groupHom C.e.inv ≫ CommGroupScheme.groupHom C.e.hom =
      𝟙 C.pin.torus.toGrp from congrArg Additive.toMul C.e.inv_hom_id, Category.id_comp] at h
  exact h

theorem unramified : C.lower.UnramifiedTorus := by
  obtain ⟨c, -⟩ := C.torus.2.1
  have h := (diagramIntegralChamber C.model C.levi.1 T t Q C.maximal C.torus.1 ⟨c⟩).2.1
  exact (C.lower.unramified_iff C.chamber).mpr (C.lower.inertia_star_of_maximal t C.maximal.1 h)

theorem intersected {G' : GroupScheme (Spec (CommRingCat.of F))}
    {k : G ⟶ G'} {N : LocalFieldIntegralModel F G'} (hk : IsIntersectedModel k M N) :
    IsIntersectedModel (j ≫ k) C.model N := by
  obtain ⟨b, hb⟩ := C.levi.2.1
  obtain ⟨a, ha⟩ := hk.2.1
  exact DiagramFixedSubtorusProof.intersected C.levi.1 (b.comp a) (hb.comp ha)

theorem mem_lattice_iff [IsAffineHom G.X.hom] (x : Space H) :
    x ∈ RationalLie.lattice C.model ↔ Lie.targetMapLinear j F x ∈ RationalLie.lattice M := by
  obtain ⟨b, hb⟩ := C.levi.2.1
  exact b.mem_lieLattice_iff hb ((GenericLie.equiv ↥𝒪[F] H).symm x)

end IntegralLeviChamber
end

namespace Unramified
open GaloisPointComparison CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
open GeometricLie ActionOrbital CentralProjection

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget.CompactFamily
open TwistedConjugacy DiagramTwistedPointProof DiagramFrame.Logarithm.Parameter.Family

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  {K : W.CompactFamily j hp I x Q} {i : {k // K.pairs.survives k}}
  {S : Common K.realization i} {U₁ : K.pairs.Restriction i.val S.source}

namespace Attached.FrameTorus
variable (T₀ : FrameTorus U₁)

abbrev Chamber := IntegralLeviChamber (S.model i).source T₀.model U₁.f T₀.t

/-- Work in the abstract centralizer, before transporting to any of
the twists. The frame torus already extends to its source model. -/
theorem exists_chamber : Nonempty T₀.Chamber := by
  obtain ⟨a, ha⟩ := (S.model i).first.2.1
  have : IsClosedImmersion a.hom.hom.hom.left := ha
  obtain ⟨z⟩ := CentralizerModelReduction.exists_hom_of_isClosedImmersion a (T₀.t ≫ U₁.f)
    (by simpa only [Category.assoc] using T₀.integral)
  exact IntegralLeviChamber.exists_chamber (S.model i).first.1 T₀.reductive z T₀.maximal
    U₁.split.1 U₁.centralizer

theorem intersected (B : T₀.Chamber) :
    IsIntersectedModel (U₁.f ≫ S.source.twist.i) B.model D.M :=
  B.intersected (S.model i).first

theorem lattice (B : T₀.Chamber) (v : Space U₁.H) :
    v ∈ RationalLie.lattice B.model ↔
      Lie.targetMapLinear (U₁.f ≫ S.source.twist.i) F v ∈ RationalLie.lattice D.M := by
  obtain ⟨a, ha⟩ := (T₀.intersected B).2.1
  exact a.mem_lieLattice_iff ha ((GenericLie.equiv ↥𝒪[F] U₁.H).symm v)

end Attached.FrameTorus
end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
