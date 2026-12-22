import Langlands.Endoscopy.Weighted.CoverLieMotion
import Langlands.Endoscopy.Weighted.PinnedCoverNormalization
import Langlands.Endoscopy.Weighted.WeightHullProof

/-! # The covering orbital integral under an action on the centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J}
  {M₀ : DiagramPinned F (SeparableClosure F)} {Y₀ : Space M₀.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {Δ : PinnedLieTarget M₀ Y₀ T₀}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable [IsAffineHom M.X.hom]

/-- An action on the common covering group and its quotient. The
    Iwasawa data concern only the connected centralizer. -/
structure WeightedMotion (Z : A.CoverCells D) where
  motion : CoverLieMotion (Cv.πD ≫ Cv.d) C.model D.S
  iwasawa : Z.CH.centralizer.IwasawaMap
  eq_map : ∀ g, motion.α g = iwasawa.map g

namespace WeightedMotion

variable (E : WeightedMotion Z)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem map_comp {H G K : GroupScheme (Spec (CommRingCat.of F))}
    (f : H ⟶ G) (g : G ⟶ K) (y : rationalPoints H) :
    rationalPoints.map (f ≫ g) y = rationalPoints.map g (rationalPoints.map f y) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

omit [CharZero F] in
theorem weight_map (g : rationalPoints P.D) : Z.weight (E.motion.α g) = Z.weight g := by
  have hp := centralizerPositivityStatement T P C L A (unitOfModel C.model) Z.CH Z.actual
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hj, _⟩ := Z.actual
  have hw := fun x => Z.CH.twistedWeight_eq_projectedWeight weightHull A.rootSet'
    A.leviSpace' A.rootSet A.leviSpace A.subtorusSpace_le x (hp.1 _) (hp.2 _)
  unfold CoverCells.weight
  rw [← hj, hw, hw, E.eq_map]
  have hh : Z.CH.centralizer.height (E.iwasawa.map g) = Z.CH.centralizer.height g := by
    funext s
    by_cases h : s ∈ parabolics A.R (A.Rr.subtorusSpace A.V.f)
    · exact E.iwasawa.height g ⟨s,h⟩
    · simp [TwistedHeightData.height, h]
  rw [hh]

omit [CharZero F] in
theorem weight (b : rationalPoints Cv.leviSc) (g : rationalPoints Cv.cover) :
    Z.weight (rationalPoints.map (Cv.πD ≫ Cv.d) (rationalPoints.map Cv.iR b * E.motion.β g)) =
      Z.weight (rationalPoints.map (Cv.πD ≫ Cv.d) g) := by
  rw [map_mul, ← E.motion.group, ← E.weight_map (rationalPoints.map (Cv.πD ≫ Cv.d) g)]
  have hm : rationalPoints.map P.incl (rationalPoints.map (Cv.πD ≫ Cv.d) (rationalPoints.map Cv.iR b)) =
      Z.CH.twisted.embedM (rationalPoints.map L.rM (rationalPoints.map Cv.πR b)) := by
    rw [Z.actual.2.2.1, ← map_comp Cv.iR, ← Cv.leviMap, map_comp Cv.πR,
      ← map_comp (L.l ≫ L.p), Category.assoc, L.inLevi, map_comp L.rM]
  have hp := (centralizerPositivityStatement T P C L A (unitOfModel C.model) Z.CH Z.actual).1
  have hw := fun g => Z.CH.twisted.centered_weight A.rootSet' A.leviSpace' g (hp g)
  unfold CoverCells.weight
  rw [map_mul, hm, ← hw, ← hw, Z.CH.twisted.centered_left]

end WeightedMotion

namespace PinnedAlignment.IntegralFamily

variable [∀ y, Fintype (J y)] {R : PinnedAlignment S B₀ Δ}
  {B₁ : ∀ y x, ClassChart B₀ y x} (I : R.IntegralFamily B₁ Z)

/-- The total of the Lie integrals with the face coefficients at a
    single covering representative, before the Lie transfer factor. -/
def total (c : X₀.I) : ℂ :=
  ∑ t, ((I.data.family (fun _ => R.factor)).W t).scalar *
    ((I.data.family (fun _ => R.factor)).W t).D.term ((I.data.family (fun _ => R.factor)).W t).m c

variable (E : WeightedMotion Z) (y : Fin n) (hm : ∀ x, CompactUnit (B₁ y x).orbit.dh)
  {c c' : X₀.I} (b : rationalPoints Cv.leviSc)
  (hb : rationalPoints.map Cv.iR b • E.motion.φ (X₀.image c) = X₀.image c')

omit [IsAffineHom M.X.hom] in
include hm in
theorem measure_motion :
    MeasurePreserving (E.motion.motion (rationalPoints.map Cv.iR b) hb).move
      (I.measure c).ν (I.measure c').ν := by
  obtain ⟨⟨x,u⟩, rfl⟩ := (B₀.index y).surjective c
  obtain ⟨⟨x',u'⟩, rfl⟩ := (B₀.index y).surjective c'
  have hs (x : J y) (v : (B₀.R y).orbit x) :=
    chart_stabilizer B₀ y x (B₁ y x).r (B₁ y x).Y I.projection (B₁ y x).lifts v
  have hp (x : J y) (v : (B₀.R y).orbit x) :=
    (chart_point B₀ y x (B₁ y x).r (B₁ y x).Y I.projection (B₁ y x).lifts v).symm
  exact E.motion.preserves _ hb ((B₁ y x).atRep u) ((B₁ y x').atRep u') I.projection
    (hp x u) (hp x' u') Cv.isCover.isConnectedReductive (hm x) (hm x')
    (hs x u) (hs x' u') (I.normalized y x u) (I.normalized y x' u')

include hm hb in
/-- Pass through the restricted twisted weight before separating the
    faces. The only compact subgroup normalizations used are on the
    original stabilizers of a single twist. -/
theorem total_eq : I.total c' = I.total c := by
  obtain ⟨f, hf⟩ := I.data.eval_faces (fun _ => R.factor) cellFace toralOrbitClosed c
  obtain ⟨f', hf'⟩ := I.data.eval_faces (fun _ => R.factor) cellFace toralOrbitClosed c'
  have h := E.motion.integral _ hb (I.measure_motion E y hm b hb) f.weight f'.weight
    (fun g => by rw [hf', hf, E.weight])
  exact f'.integral.symm.trans (h.trans f.integral)

end PinnedAlignment.IntegralFamily
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
