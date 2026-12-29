import Langlands.Endoscopy.Weighted.DiagramFrameLogarithm
import Langlands.Endoscopy.Weighted.DiagramPowerLiftProof
import Langlands.Endoscopy.Weighted.PairedReductionHaarProof
import Langlands.Endoscopy.Weighted.PositiveFaceMass

/-! # Haar transport from the quotient torus to the connected fixed torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj ValuativeRel NNReal ENNReal Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted
open CharZeroLocalField GaloisPointComparison Langlands.Endoscopy.Weighted.Unramified

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem points_power {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    {f : T.toGrp ⟶ U.toGrp} {g : U.toGrp ⟶ T.toGrp} {n : ℕ}
    (h : f ≫ g = CommGroupScheme.groupHom (n • 𝟙 T)) (x : rationalPoints T.toGrp) :
    rationalPoints.map g (rationalPoints.map f x) = x ^ n := by
  have e : rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [← e, h, rationalPoints.map_apply, DiagramPowerLiftProof.groupHom_nsmul_hom,
    MonObj.comp_pow]
  rfl

private local instance (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] :
    TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
private local instance (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] :
    MeasurableSpace (rationalPoints T.toGrp) := borel _
private local instance (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] :
    BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
private local instance (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
    [LocallyOfFiniteType T.X.hom] :
    IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp

private theorem maps_positive {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] [IsAffine U.X.left] (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (f : T.toGrp ⟶ U.toGrp) :
    Set.MapsTo (rationalPoints.map f) (torusPositive T hT : Set (rationalPoints T.toGrp))
      (torusPositive U hU) := by
  intro x hx
  change Tendsto (fun i : ℕ => x ^ (ringChar 𝓀[F] ^ i)) atTop (𝓝 1) at hx
  change Tendsto (fun i : ℕ => rationalPoints.map f x ^ (ringChar 𝓀[F] ^ i)) atTop (𝓝 1)
  have hf : Continuous (rationalPoints.map f) := continuous_rationalPointMap F f.hom.hom
  simpa only [Function.comp_def, map_pow, map_one] using (hf.tendsto 1).comp hx

namespace DiagramFrame
variable [CharZero F] {D : DiagramReference F} (P : DiagramFrame D)
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  (O : DiagramOrigin Z B)

attribute [local instance] affineU affineW affineS
private local instance affU : IsAffine P.U.X.left := isAffine_of_isAffineHom P.U.toGrp.X.hom
private local instance affW : IsAffine P.W.X.left := isAffine_of_isAffineHom P.W.toGrp.X.hom

include O in
/-- The fixed-to-quotient map is a bijection on the positive subgroups
in every frame. Only tameness of the twisting period is used here. -/
theorem positive_bijOn :
    Set.BijOn (rationalPoints.map (P.w ≫ P.π))
      (torusPositive P.W P.torus : Set (rationalPoints P.W.toGrp))
      (torusPositive P.U P.maxU.1) := by
  have : Smooth P.W.toGrp.X.hom := P.torus.smooth
  have : Smooth P.U.toGrp.X.hom := P.maxU.1.smooth
  let : T2Space (rationalPoints P.W.toGrp) := rationalPoint_t2Space F P.W.toGrp
  let : T2Space (rationalPoints P.U.toGrp) := rationalPoint_t2Space F P.U.toGrp
  obtain ⟨n, hn, hp, hθ⟩ := O.tame
  have hβ := DiagramRemovalProof.pow_eq_one_of_restrict P.f P.s₀ P.maxS₀.2.1 D.θ P.β P.restrict hθ
  obtain ⟨N⟩ := diagramFixedIsogeny P.maxS.1 P.maxU.1 P.torus P.β n hn hβ P.w P.π
    P.fixed P.quotient
  refine ⟨maps_positive P.torus P.maxU.1 _, ?_, ?_⟩
  · intro x hx y hy e
    apply (proPPower _ _ n (torusPositive_properties P.W P.torus).2.1 hp).injOn hx hy
    exact (points_power N.left x).symm.trans
      ((congrArg (rationalPoints.map N.r) e).trans (points_power N.left y))
  · intro y hy
    obtain ⟨z, hz, he⟩ :=
      (proPPower _ _ n (torusPositive_properties P.U P.maxU.1).2.1 hp).surjOn hy
    exact ⟨_, maps_positive P.maxU.1 P.torus N.r hz, (points_power N.right z).trans he⟩

include O in
/-- The original Haar measure determines the fixed torus Haar measure
uniquely. Testing local transport on the positive subgroup suffices. -/
theorem haar_transport (du : pointMeasure P.U) (hu : du.IsHaarMeasure) :
    (∃! dw : pointMeasure P.W, MatchesHaar (rationalPoints.map (P.w ≫ P.π)) dw du) ∧
    ∀ dw : pointMeasure P.W, MatchesHaar (rationalPoints.map (P.w ≫ P.π)) dw du ↔
      dw.IsHaarMeasure ∧ dw (torusPositive P.W P.torus : Set (rationalPoints P.W.toGrp)) =
        du (torusPositive P.U P.maxU.1 : Set (rationalPoints P.U.toGrp)) := by
  have : Smooth P.W.toGrp.X.hom := P.torus.smooth
  have : Smooth P.U.toGrp.X.hom := P.maxU.1.smooth
  let : T2Space (rationalPoints P.W.toGrp) := rationalPoint_t2Space F P.W.toGrp
  let : T2Space (rationalPoints P.U.toGrp) := rationalPoint_t2Space F P.U.toGrp
  let : LocallyCompactSpace (rationalPoints P.W.toGrp) := rationalPoint_locallyCompactSpace F P.W.toGrp
  let : LocallyCompactSpace (rationalPoints P.U.toGrp) := rationalPoint_locallyCompactSpace F P.U.toGrp
  let : SecondCountableTopology (rationalPoints P.W.toGrp) :=
    rationalPoint_secondCountableTopology F P.W.toGrp
  let : SecondCountableTopology (rationalPoints P.U.toGrp) :=
    rationalPoint_secondCountableTopology F P.U.toGrp
  obtain ⟨ho, hp, -⟩ := torusPositive_properties P.W P.torus
  let K : OpenSubgroup (rationalPoints P.W.toGrp) := ⟨torusPositive P.W P.torus, ho⟩
  let f := rationalPoints.map (P.w ≫ P.π)
  have hb := P.positive_bijOn O
  have hi : IsCompactOpenIso f K :=
    ⟨continuous_rationalPointMap F (P.w ≫ P.π).hom.hom,
      isCompact_iff_compactSpace.mpr hp.compactSpace, hb.injOn,
      hb.image_eq.symm ▸ (torusPositive_properties P.U P.maxU.1).1⟩
  refine ⟨(haarTransport f ⟨K, hi⟩).2.1 du hu, fun dw => ⟨fun h => ⟨h.1, ?_⟩, ?_⟩⟩
  · exact (h.image_eq hi (Set.Subset.refl _)).trans (congrArg du hb.image_eq)
  · rintro ⟨hw, e⟩
    exact ⟨hw, hu, K, hi, e.trans (congrArg du hb.image_eq.symm)⟩

/-- The fixed torus measure with its local comparison to the chosen
endoscopic measure. -/
def fixedHaar (du : pointMeasure P.U) (hu : du.IsHaarMeasure) :
    {dw : pointMeasure P.W // MatchesHaar (rationalPoints.map (P.w ≫ P.π)) dw du} :=
  Classical.indefiniteDescription _ (P.haar_transport O du hu).1.exists

theorem fixedHaar_mass (du : pointMeasure P.U) (hu : du.IsHaarMeasure) :
    (P.fixedHaar O du hu).val (torusPositive P.W P.torus : Set (rationalPoints P.W.toGrp)) =
      du (torusPositive P.U P.maxU.1 : Set (rationalPoints P.U.toGrp)) :=
  (((P.haar_transport O du hu).2 _).mp (P.fixedHaar O du hu).property).2

end DiagramFrame
end Langlands.Endoscopy.Weighted
