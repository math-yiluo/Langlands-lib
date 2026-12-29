import Langlands.Endoscopy.Weighted.PinnedFrameCentralizer
import Langlands.Endoscopy.Weighted.DiagramFrameRefinement
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.PositiveLeviCentralizer
import Langlands.GroupScheme.Rational.TorusCentralizerFactorization
import Langlands.GroupScheme.SimplyConnected.SplitTorusCentralizerDerivedGeometricReduction

/-! # Covering representatives in the actual ambient connected centralizer -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 230000

namespace FrameLeviCover
variable {F : Type} [Field F] {G M H : GroupScheme (Spec (CommRingCat.of F))}
  {i : M ⟶ G} {j : H ⟶ M} {A T : CommGroupScheme (Spec (CommRingCat.of F))}
  {a : A.toGrp ⟶ G} {t : T.toGrp ⟶ M}

/-- A Levi of a Levi is the centralizer of a split subtorus in the ambient
group. Use the largest central split torus of the smaller group. -/
theorem nested (hG : IsConnectedReductive G)
    (ha : IsSplitSubtorus a) (hi : (torusCentralizer a).IsRepresentedBy i)
    (ht : IsSplitSubtorus t) (hj : (torusCentralizer t).IsRepresentedBy j) :
    ∃ (Z : CommGroupScheme (Spec (CommRingCat.of F))) (z : Z.toGrp ⟶ G),
      IsSplitSubtorus z ∧ (torusCentralizer z).IsRepresentedBy (j ≫ i) := by
  have hM := splitTorusCentralizerReductive F G hG A a ha.1 M i hi
  have hH := splitTorusCentralizerReductive F M hM T t ht.1 H j hj
  have := hG.smooth
  have := hG.isAffineHom
  have := hM.smooth
  have := hM.isAffineHom
  have := hH.smooth
  have := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : Mono i.hom.hom := hi.1
  have : Mono j.hom.hom := hj.1
  have hcl := (ht.1.isClosedSubgroup_torusCentralizer t hj).comp
    (ha.1.isClosedSubgroup_torusCentralizer a hi)
  obtain ⟨Z, z, hz, hu⟩ := exists_largestCentralSplitTorus H (finiteType_coordinateAlgebra H)
  let b := torusCentralizerFactor a hi
  have hb : IsCentral b := isCentral_torusCentralizerFactor a hi
  have hb' : SubgroupFunctor.range b ≤ torusCentralizer t := by
    intro U g hg V q x
    obtain ⟨r, rfl⟩ := SubgroupFunctor.mem_range.mp hg
    exact hb U r V q (x ≫ t.hom.hom)
  let l := hj.factorHom b hb'
  have hl : l ≫ j = b := hj.factorHom_comp b hb'
  have hlc : IsCentral l := by
    apply isCentral_of_range_le_torusCentralizer hj.1
    rw [hl]
    intro U g _ V q y
    exact (commute_of_mem_center (hb V y) (q ≫ g)).symm
  obtain ⟨p, hp⟩ := hu A l ha.1 hlc
  obtain ⟨r, hr⟩ := hu T _ ht.1 (isCentral_torusCentralizerFactor t hj)
  have h₁ : p ≫ z ≫ j ≫ i = a := by
    rw [← Category.assoc, hp, ← Category.assoc, hl, torusCentralizerFactor_comp]
  have h₂ : r ≫ z ≫ j ≫ i = t ≫ i := by
    rw [← Category.assoc, hr, ← Category.assoc, torusCentralizerFactor_comp]
  refine ⟨Z, z ≫ j ≫ i, ⟨hz.1.1, hz.1.2.comp hcl⟩, hcl.mono_overHom, le_antisymm
    (IsCentral.range_le_torusCentralizer_comp z hz.2 _) ?_⟩
  intro U g hg
  have hgi := hi.2.ge U ((torusCentralizer_le_of_factor _ _ p h₁) U hg)
  obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.mp hgi
  have hgj : u ∈ ((torusCentralizer (t ≫ i)).comap i).carrier U :=
    (torusCentralizer_le_of_factor _ _ r h₂) U hg
  rw [torusCentralizer_comp_comap_of_mono, ← hj.2] at hgj
  obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hgj
  exact SubgroupFunctor.mem_range.mpr ⟨w, by rw [Grp.comp_hom_hom, Category.assoc]⟩

end FrameLeviCover

namespace Unramified.PinnedLevi.GeometricTarget.CompactFamily.Attached
open GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}
  {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  {K : W.CompactFamily j hp I x Q} {i : {k // K.pairs.survives k}} {S : Common K.realization i}
  {k : {k // K.pairs.survives k}} (N : Attached S k)

theorem reductive : IsConnectedReductive N.point.D :=
  (N.models.model.reductive.isConnectedReductive_algebraMap F).of_iso N.models.model.model.genericIso.symm

theorem large_levi :
    ∃ (Z : CommGroupScheme (Spec (CommRingCat.of F))) (z : Z.toGrp ⟶ N.point.D),
      IsSplitSubtorus z ∧ (torusCentralizer z).IsRepresentedBy N.large := by
  obtain ⟨Z, z, hz, hj⟩ := N.models.centralizer
  have hcl := hz.1.isClosedSubgroup_torusCentralizer z hj
  refine ⟨Z, z, hz, (IsClosedSubgroup.iso_comp (S.model k).q hcl).mono_overHom, ?_⟩
  exact (SubgroupFunctor.range_iso_comp (S.model k).q _).trans hj.2

variable {Z : CommGroupScheme (Spec (CommRingCat.of F))} (a : Z.toGrp ⟶ Q.W.toGrp)
  (u : K.parameter.orbitAt S.source)

/-- The same rational torus supplies the smaller Levi and the covering
representatives in the actual connected centralizer attached to a survivor. -/
structure Descent where
  torus : K.parameter.TorusAt S.source u
  placement : DiagramFrame.Logarithm.Parameter.TorusAt.Placement (V := K.pairs) (i := i.val) torus a
  refinement : placement.lower.Refinement (placement.lower.f ≫ N.large)

theorem exists_descent (ha : IsSplitSubtorus a) : Nonempty (N.Descent a u) := by
  obtain ⟨t⟩ := K.parameter.exists_torusAt S.source u
  obtain ⟨M⟩ := t.exists_placement (V := K.pairs) (i := i.val) a ha
  obtain ⟨_, _, hz, hj⟩ := N.large_levi
  obtain ⟨_, _, hb, hm⟩ := FrameLeviCover.nested N.reductive hz hj M.lower.split M.lower.centralizer
  obtain ⟨E'⟩ := M.lower.exists_refinement N.reductive hb hm
  exact ⟨⟨t, M, E'⟩⟩

end Unramified.PinnedLevi.GeometricTarget.CompactFamily.Attached
end Langlands.Endoscopy.Weighted
