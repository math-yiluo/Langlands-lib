import Langlands.Endoscopy.Nonstandard.LaurentHalfReduction
import Langlands.Endoscopy.Nonstandard.FullLeviUnitSumProof
import Langlands.Endoscopy.Weighted.LocalOrbitSectionProof
import Langlands.Endoscopy.Weighted.PairedAtTransferProof

/-! # Orbital integral comparison for a pinned Laurent family -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard RootInduction
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel _root_.CategoryTheory.MonObj
open ToralTwist

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra RelativeVector.affine
attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType
attribute [local instance] relativeMeasurable relativeBorel

private theorem compare_section
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom]
    (hG : IsConnectedReductive G) (B : IntegralModel ↥𝒪[F] F G)
    (I : RelativeVector B.group) (Z : RelativeVector G)
    (i : M ⟶ G) (hi : ∃ g : M = G, i = eqToHom g)
    (x : RationalLie.Space M) (O : LocalOrbit i x)
    {T J : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType J.X.hom] (hJ : IsTorus J.toGrp) (φ : T ≅ J) (r : T.toGrp ⟶ M)
    (hr : (elementCentralizer M x.toMul).IsRepresentedBy r)
    (D : LocalParabolics B i) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (pr : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V) (dv : Measure V) [dv.IsAddHaarMeasure]
    (m : (O.data D pr dv).Measures) (f : (O.data D pr dv).TorusIdentifications T) :
    let y := targetMapLinear i F x
    letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
    letI : MeasurableSpace (rationalPoints T.toGrp) := borel _
    letI : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology F J.X
    letI : MeasurableSpace (rationalPoints J.toGrp) := borel _
    ∀ (dt : pointMeasure T), dt.IsHaarMeasure → LieSumData.InducedByTorus f dt m →
    ∃ (j : (J.toGrp : GroupScheme (Spec (CommRingCat.of F))) ≅
        fibreGroup Z.adjointAction (lieSectionEquiv Z y)) (hf : LieSection.FiniteClasses Z y)
        (dt' : pointMeasure J) (_ : dt'.IsHaarMeasure),
      dt' = dt.map (rationalPoints.map (CommGroupScheme.groupHom φ.hom)) ∧
      (O.data D pr dv).unitOrbitalSum m = (LieSection.ofTangent hG B I Z y j hf).orbital dt' := by
  obtain ⟨g, rfl⟩ := hi
  subst M
  have hx : targetMapLinear (eqToHom (rfl : G = G)) F x = x :=
    FullLevi.targetMapLinear_id x
  rw [hx]
  intro y dt hdt hu
  obtain ⟨j, hf, h⟩ := localOrbitSection hG B I Z x O hJ φ r hr
  obtain ⟨dt', ht, hd, he⟩ := h dt hdt
  exact ⟨j, hf, dt', ht, hd, he D pr dv m f hu⟩

private def originalChart
    {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ] {σ : Γ →* D.datum.Aut}
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {h : IsLevi D σ Set.univ}
    (U : StableLieFamily h π e) (m : U.MeasureSystem) {b : RegularParameter π σ Set.univ}
    {X : ToralPoint D (SeparableClosure F)} (C : (U.withMeasures m).Chart b X) : U.Chart b X :=
  ⟨C.hx, C.T, C.j, C.hj, C.hm, C.g, C.z, C.hz, C.hg, C.c, C.conj, C.d, C.hd⟩

/-- The full-row unit identity and the tangent-section comparison give the
required stable identity for every measure system. -/
theorem laurentHalfReduction : LaurentHalfReductionStatement := by
  intro hpinned hcam D Γ _ _ σ S h hS k _ _ hk hσ π V _ _ _ e R p _ _ hp hn P q hq M W
  subst S
  obtain ⟨U, hA, hu, hi, I, Z, hgeo⟩ := hpinned σ h k hk hσ π e R p hp hn P q hq M
  refine ⟨U, hA, hu, ?_⟩
  intro m b X C dt hdt huse
  obtain ⟨u, c, hc, he, hr, hpin⟩ := hgeo b X (originalChart U m C)
  obtain ⟨J, L, φ, hφ⟩ := hcam σ k hk π P q hq M W X c hc hr C.T C.hm.1
    ((U.withMeasures m).coordinates C) ((U.withMeasures m).toralChart C)
  obtain ⟨f, hf⟩ := huse (full h)
  let A := U.Ci (full h)
  let Y := U.Ui (full h)
  let t := U.parameter b.val (full h)
  obtain ⟨j, hfin, dt', ht, hmap, hint⟩ := compare_section A.redG A.B I Z A.i hi (Y.y t)
    (Y.orbit t) J.torus.isTorus φ C.j C.hj A.parabolics
    (LeviHeight.project A.P A.L (U.A (full h)).η ((U.A (full h)).frame e) Y.height) volume
    ((U.withMeasures m).measures b.val (full h)) f dt hdt hf
  obtain ⟨pin⟩ := hpin W J j hfin
  refine ⟨u, c, hc, J, _, pin, L, φ, dt', ht, he, hr, hφ, hmap, ?_⟩
  exact (fullLeviUnitSum (U.withMeasures m) b.val X C).trans
    (congrArg (fun a : ℂ => (toralDiscriminantFactor X : ℂ) * a) hint)

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
