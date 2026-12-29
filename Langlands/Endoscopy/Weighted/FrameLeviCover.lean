import Langlands.Endoscopy.Weighted.LeviPreimage
import Langlands.Endoscopy.Weighted.DiagramLeviCoverProof
import Langlands.Endoscopy.Weighted.CoverLieSplitting
import Langlands.Endoscopy.Weighted.CoverToralLift
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.SimplyConnected.SplitTorusCentralizerCoverPreimageProof
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReductiveProof

/-! # The covering Levi and the ambient central summand -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie
open scoped GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {i : H ⟶ G}

/-- The inverse image of the smaller Levi in the simply connected cover
of the derived group of the ambient connected centralizer. -/
structure FrameLeviCover (i : H ⟶ G) where
  A : CommGroupScheme (Spec (CommRingCat.of F))
  a : A.toGrp ⟶ G
  split : IsSplitSubtorus a
  levi : (torusCentralizer a).IsRepresentedBy i
  D : GroupScheme (Spec (CommRingCat.of F))
  C : GroupScheme (Spec (CommRingCat.of F))
  d : D ⟶ G
  π : C ⟶ D
  cover : IsSimplyConnectedDerivedCover d π
  P : GroupScheme (Spec (CommRingCat.of F))
  red : IsConnectedReductive P
  j : P ⟶ C
  f : P ⟶ H
  square : LeviPreimage (π ≫ d) i j f

namespace FrameLeviCover

theorem exists_of_cover {A : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : A.toGrp ⟶ G} (ha : IsSplitSubtorus a) (hi : (torusCentralizer a).IsRepresentedBy i)
    {D C : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} {π : C ⟶ D}
    (h : IsSimplyConnectedDerivedCover d π) :
    ∃ (P : GroupScheme (Spec (CommRingCat.of F))) (j : P ⟶ C) (f : P ⟶ H),
      IsConnectedReductive P ∧ LeviPreimage (π ≫ d) i j f := by
  have hH := splitTorusCentralizerReductive F G h.isConnectedReductive A a ha.1 H i hi
  have := hH.isAffineHom
  have := hH.smooth
  obtain ⟨T, t, ht⟩ := TorusExistence.exists_isMaximalTorus H
  obtain ⟨D', C', d', π', h'⟩ := simplyConnectedDerivedCoverExistence F H hH
  obtain ⟨_, _, P, j, f, _, hj, hP, he, hr, _⟩ := splitTorusCentralizerCoverPreimage F G D C d π
    h.isConnectedReductive h.isDerivedSubgroup h.isSimplyConnectedCover.isSimplyConnected
    h.isSimplyConnectedCover.isCentralIsogeny A a ha H i hi D' C' d' π' h' T t ht
  exact ⟨P, j, f, hP, hi.1, ⟨hj.1, hr⟩, he⟩

theorem exists_of_levi (hG : IsConnectedReductive G)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ G}
    (ha : IsSplitSubtorus a) (hi : (torusCentralizer a).IsRepresentedBy i) :
    Nonempty (FrameLeviCover i) := by
  obtain ⟨D, C, d, π, h⟩ := simplyConnectedDerivedCoverExistence F G hG
  obtain ⟨P, j, f, hP, hsq⟩ := exists_of_cover ha hi h
  exact ⟨⟨A, a, ha, hi, D, C, d, π, h, P, hP, j, f, hsq⟩⟩

variable [CharZero F] [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Lie centrality gives the full group-scheme stabilizer in characteristic zero. -/
theorem central (hG : IsConnectedReductive G) {Z : Space G}
    (hz : Z ∈ (LieAlgebra.center F (Space G) : Submodule F (Space G))) :
    Lie.elementCentralizer G Z.toMul = ⊤ := by
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨C, c, hc, hcl⟩ := Lie.elementCentralizer_isClosedRepresentable G Z.toMul
  have : Smooth C.X.hom := affineCartierSmooth F C hcl.isAffineHom hcl.locallyOfFiniteType
  have he := (LieModule.mem_maxTrivSubmodule F (Space G) (Space G) Z).mp hz
  refine hc.2.symm.trans (lieSubgroupEquality F G C c hcl ?_)
  intro Y
  have hy : Additive.ofMul Y ∈ Lie.elementCentralizerLie G Z.toMul := by
    let b := Lie.finiteCoordinates G
    apply (Lie.mem_elementCentralizerLie_iff_adjointDifferential b Z.toMul Y).mpr
    change Lie.adjointDifferentialLieHom b (Additive.ofMul Y)
      (b.equiv (.of (CommRingCat.of F) F) Z) = 0
    rw [Lie.adjointDifferentialLieHom_apply_bracket, he, map_zero]
  have := hcl.isAffineHom
  obtain ⟨y, hy'⟩ := (Lie.mem_range_targetMapLinear_iff hc (Additive.ofMul Y)).mpr hy
  exact ⟨y.toMul, congrArg (fun W => W.toMul.val) hy'⟩

variable (B : FrameLeviCover i)
instance affine : IsAffineHom B.P.X.hom := B.red.isAffineHom
instance smooth : Smooth B.P.X.hom := B.red.smooth

theorem injective (E : Type) [CommRing E] [Algebra F E] :
    Function.Injective (Lie.targetMapLinear B.f E) := by
  have := B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have := B.square.represents.1
  apply DiagramLeviCoverProof.injective_of_square B.square.commutes E
  exact fun _ _ h => Additive.toMul.injective (CoverDifferential.injective_coeff B.cover E
    (congrArg Additive.toMul h))

omit [CharZero F] in
/-- Pull the differential image back through the actual Levi square. -/
theorem lift [IsAffineHom B.C.X.hom] (x : Space H) (w : Space B.C)
    (he : Lie.targetMapLinear (B.π ≫ B.d) F w = Lie.targetMapLinear i F x) :
    ∃ u, Lie.targetMapLinear B.f F u = x := by
  have : Mono i.hom.hom := B.square.mono
  have hm : w ∈ LinearMap.range (Lie.targetMapLinear B.j F) := by
    apply (Lie.mem_range_targetMapLinear_iff B.square.represents w).mpr
    rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
    exact ⟨x.toMul.val, congrArg (fun W => W.toMul.val) he.symm⟩
  obtain ⟨u, rfl⟩ := hm
  refine ⟨u, Lie.targetMapLinear_injective i F ?_⟩
  rw [← DiagramLeviCoverProof.targetMapLinear_comp, ← B.square.commutes,
    DiagramLeviCoverProof.targetMapLinear_comp, he]

/-- Separate the ambient central term before passing to the covering Levi. -/
theorem split_vector (x : Space H) : ∃ (z : Space H) (w : Space B.P),
    Lie.elementCentralizer G (Lie.targetMapLinear i F z).toMul = ⊤ ∧
    Lie.targetMapLinear B.f F w + z = x := by
  have := B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have h := CoverDifferential.complement B.cover.isConnectedReductive B.cover
  have hx : Lie.targetMapLinear i F x ∈ LinearMap.range (Lie.targetMapLinear (B.π ≫ B.d) F) ⊔
      (LieAlgebra.center F (Space G) : Submodule F (Space G)) := by
    rw [h.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨_, ⟨w, rfl⟩, Z, hZ, he⟩ := Submodule.mem_sup.mp hx
  have htop := central B.cover.isConnectedReductive hZ
  have hz : Z ∈ LinearMap.range (Lie.targetMapLinear i F) := by
    apply (Lie.mem_range_targetMapLinear_iff B.levi Z).mpr
    have hc := Lie.mem_center_lie_of_elementCentralizer_eq_top Z.toMul htop
    exact fun V b t => hc V b (t ≫ B.a.hom.hom)
  obtain ⟨z, rfl⟩ := hz
  obtain ⟨u, hu⟩ := B.lift (x - z) w (by rw [map_sub]; exact eq_sub_of_add_eq he)
  exact ⟨z, u, htop, sub_eq_iff_eq_add.mp hu.symm |>.symm⟩

end FrameLeviCover
end Langlands.Endoscopy.Weighted
