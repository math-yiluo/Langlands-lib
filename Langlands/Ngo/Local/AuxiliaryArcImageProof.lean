import Langlands.Ngo.Local.AuxiliaryArcImage
import Langlands.Ngo.Local.AuxiliaryCameralCoverProof
import Langlands.Ngo.Local.AuxiliaryLoopEvaluationProof
import Langlands.Ngo.Local.CameralComponentQuotientProof
import Langlands.Ngo.Local.AuxiliaryPicardComparisonProof
import Langlands.Ngo.Local.CameralComponentsProof
import Langlands.Ngo.Local.CameralSplittingProof
import Langlands.Ngo.CameralRootOpenProof

/-! # Auxiliary components over the common monodromy field -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.IdentityComponent Langlands.Topology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.Ngo.Cameral Multiplicative

universe u v g z

private def PointedQuotient {K : Type u} [Field K] [IsAlgClosed K]
    (D : BasedDatum.{v,u,u}) (π : Inertia K →* D.datum.weylGroup)
    (E : IntermediateField (LaurentSeries K) (GeometricClosure K))
    (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
    (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K)
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (l : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →*
      FixedWeil.points (cameralAction a) (characterAction D.datum)
        (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)))
    (S : Set (Multiplicative (cocharacterRep D π).Coinvariants)) : Prop :=
  ∃ (_ : FiniteDimensional (LaurentSeries K) E) (_ : IsGalois (LaurentSeries K) E)
    (P : IndSchemePresentation (grassmannian G)), P.FiniteType ∧
    let A := CommAlgCat.of (CommRingCat.of K) K
    let Y := (Picard.functorOfTwists twistedTorsorStatement G).obj A
    letI : TopologicalSpace Y := P.geometricTopology
    ∃ (_ : SeparatelyContinuousMul Y)
      (q : Multiplicative (cocharacterRep D π).Coinvariants →* ComponentGroup Y),
      RealizesPointedComponents D π E a x G l P q ∧ (∀ m, q m = 1 ↔ m ∈ S)

variable {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u})
    (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
    [Module.Finite (PowerSeries K) (cameralAlgebra a)]
    (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K)
    (h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x)

set_option maxHeartbeats 1400000 in
private theorem pointedQuotient_of_loop
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (l : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →*
      FixedWeil.points (cameralAction a) (characterAction D.datum)
        (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K))) :
    let π := cameralMonodromy D.datum x h
    ∀ [FiniteDimensional (LaurentSeries K) (monodromyField π)]
      [IsGalois (LaurentSeries K) (monodromyField π)]
      (r : normalizedCameral a →ₐ[PowerSeries K] branchIntegers π), IsCameralBranch a x h r →
    let y := genericBranch (C := cameralAlgebra a) (F := LaurentSeries K) (L := monodromyField π) r
    ∀ (v : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →*
        Multiplicative (cocharacterRep D π).Coinvariants)
      (S : Set (Multiplicative (cocharacterRep D π).Coinvariants)),
    (∀ w, HasCameralClass D (branchGalois π) π
      (weilGenericEval (cameralAction a) (characterAction D.datum) y (l w)) (v w)) →
    HasLoopComponentQuotient twistedTorsorStatement G v S →
    PointedQuotient D π (monodromyField π) a x G l S := by
  intro π hfin hgal r hr y v S hv hq
  obtain ⟨hs, P, hP, hc, q, hsur, hk, he, hm⟩ := hq
  refine ⟨hfin, hgal, P, hP, hc, q, ⟨y, ?_, hsur, hk, v, hs, fun w => ⟨hv w, he w⟩⟩, hm⟩
  intro f
  refine Eq.trans (congrArg (fun w : monodromyField π => w.val) ?_) (hr.2.1 f)
  exact (genericBranch_tmul (R := PowerSeries K) (F := LaurentSeries K) (L := monodromyField π)
    (C := cameralAlgebra a) r 1 (cameralFunction a f)).trans (by rw [map_one, one_mul])

variable
    (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
    (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor (cameralAction a) (characterAction D.datum))
    (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j))

set_option maxHeartbeats 1800000 in
private theorem pointedQuotient_of_components
    (hres : CameralComponentResult.{u,v,g} D a x h G j hj) :
    let π := cameralMonodromy D.datum x h
    haveI : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
    ∃ S, PointedQuotient D π (monodromyField π) a x G.toGrp (weilLoop j) S := by
  let _ := discResidue K
  have : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨r, s, hr, hs, hfin, hgal, _, _, _, _, _, _, _, f, hf, _, hn⟩ := hres
  obtain ⟨_, _, hg, H, hA, hS, d, _, _, _, _, hseq⟩ := hn
  have hq := cameralComponentQuotient.{u,u,u,u,u}.1 twistedTorsorStatement _ _ hseq
  exact ⟨_, pointedQuotient_of_loop D a x h G.toGrp (weilLoop j) r hr (f.comp (weilLoop j)) _
    (fun w => hf (weilLoop j w)) hq⟩

set_option maxHeartbeats 1800000 in
private theorem pointedQuotient_of_duals
    (hres : CameralDualResult.{u,v,g,z} D a x h G j hj) :
    let π := cameralMonodromy D.datum x h
    haveI : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
    ConnectedSpace ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj
      G.toGrp).X.left ∧
    PointedQuotient D π (monodromyField π) a x G.toGrp (weilLoop j)
      {m | coinvariantMap D π m.toAdd = 0} := by
  let π := cameralMonodromy D.datum x h
  let _ : Algebra (PowerSeries K) (monodromyField π) := inferInstance
  let _ : IsScalarTower (PowerSeries K) (LaurentSeries K) (monodromyField π) := inferInstance
  let _ := discResidue K
  have : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨r, s, hr, hs, hfin, hgal, _, _, _, _, _, _, _, f, hf, _, hn, _⟩ := hres
  obtain ⟨hc, _, hg, H, hA, hS, d, _, _, _, _, hseq⟩ := hn
  let y := genericBranch (C := cameralAlgebra a) (F := LaurentSeries K) (L := monodromyField π) r
  have hq := cameralComponentQuotient.2 D (branchGalois π) π (cameralAction a) y
    twistedTorsorStatement _ (weilLoop j) f hseq
  exact ⟨hc, pointedQuotient_of_loop D a x h G.toGrp (weilLoop j) r hr (f.comp (weilLoop j)) _
    (fun w => hf (weilLoop j w)) hq⟩

omit [IsAlgClosed K] in
private theorem auxiliary_monodromyField (π : Inertia K →* D.datum.weylGroup) :
    monodromyField (auxiliaryWeyl D π) = monodromyField π := by
  apply congrArg IntermediateField.fixedField
  apply Subgroup.ext
  intro w
  change weylEquiv D (π w) = 1 ↔ π w = 1
  rw [← map_one (weylEquiv D), (weylEquiv D).injective.eq_iff]

set_option maxHeartbeats 4600000 in
/-- The auxiliary embedding computes the component image over each chosen lift. -/
theorem auxiliaryArcImage : AuxiliaryArcImageStatement.{u,v,g,z} := by
  intro K _ _ D hg a _ ha J _ _ e H j _ _ hj
  have : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
  let a₁ := a.comp (auxiliaryBase K D)
  have hc := auxiliaryCameralCover K D
  have hg₁ := hc.1.mpr hg
  have ha₁ : a₁ (rootDiscriminant K (datum D)) ≠ 0 := by
    rw [show a₁ (rootDiscriminant K (datum D)) = a (rootDiscriminant K D.datum) from
      congrArg a hc.2.1]
    exact ha
  obtain ⟨N⟩ := cameralRootOpen K _ _ _ (datum D) (base D) hg₁ (fixedModel hg₁)
  have hA : IsAffine N.group.toGrp.X.left := N.affine
  have hS : Smooth N.group.toGrp.X.hom := N.smooth
  let G := arcGroup a₁ N.group
  let j₁ := arcRootComparison (J := N.group) a₁ N.pointsIso
  let C := (Diagonalizable.groupScheme (CommRingCat.of (PowerSeries K)) (Q D)).toGrp
  obtain ⟨hfin₁, hA₁, hS₁, hj₁, _, hall⟩ :=
    @cameralComponents.{u,v,g} K _ _ (auxiliary D) hg₁ a₁ ha₁ N.group hA hS N.pointsIso
  have hAG : IsAffine G.toGrp.X.left := hA₁
  have hSG : Smooth G.toGrp.X.hom := hS₁
  have : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨i, p, hi, ht, hp, hs, hk, hev⟩ := auxiliaryLoopEvaluation.{u,v,u} K D hg
    (auxiliaryBase K D) (fun _ => rfl) a J N.group e N.pointsIso
  refine ⟨N.group, hA, hS, N.pointsIso, hA₁, hS₁, i, p, hi, ht, hp, hs, hk, ?_⟩
  intro x hx h hres
  let π := cameralMonodromy D.datum x h
  let E := monodromyField π
  let x₁ := x.comp (auxiliaryRestriction K D)
  obtain ⟨hx₁, h₁, hπ⟩ := hc.2.2.2 a x hx h
  have hE := auxiliary_monodromyField D π
  refine ⟨hx₁, ⟨h₁, hπ⟩, hE, ?_⟩
  obtain ⟨_, _, hres₁⟩ := hall x₁ hx₁
  have hQ₁ := pointedQuotient_of_components (auxiliary D) a₁ x₁ h₁ G j₁ hj₁ hres₁
  change cameralMonodromy (auxiliary D).datum x₁ h₁ = auxiliaryWeyl D π at hπ
  dsimp only at hQ₁
  rw [hπ, hE] at hQ₁
  obtain ⟨hconn, hfin, hgal, P, hP, hcP, q, hq, hm⟩ :=
    pointedQuotient_of_duals D a x h H j hj hres
  obtain ⟨_, _, _, U, hU, hcU, q₁, hq₁, _⟩ := hQ₁
  refine ⟨hfin, hgal, P, U, hP, hU, hcP, hcU, q, q₁, hq, hq₁, hm, ?_⟩
  obtain ⟨y, hy, hq⟩ := hq
  obtain ⟨y₁, hy₁, hq₁⟩ := hq₁
  obtain ⟨_, _, _, hgen, _⟩ := cameralSplitting D.base hg x h
  have hcompat := hev E y y₁ (fun f => Subtype.ext ((hy₁ f).trans (hy _).symm))
  exact auxiliaryPicardComparison D (branchGalois π) π hgen twistedTorsorStatement
    H.toGrp G.toGrp C i p (RelativeTorus.IsTorus.of_isSplitTorus ht) hp hs hk hconn P U
    _ _ q q₁ hcompat hq hq₁ (fun m => (hm m).mp)

end Langlands.Ngo.Local
