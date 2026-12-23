import Langlands.Endoscopy.Weighted.CoverWeightedMotion
import Langlands.Endoscopy.Weighted.LeviCompactPermutation

/-! # Twist contributions with common quotient measures on a covering Levi -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified.SurvivingClasses

open scoped Classical
universe u v w t e l s

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Fin n → Type s} [∀ y, Fintype (ι y)]
  {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular} (S : SurvivingClasses P j ι)

/-- One twist with the component orders cleared, before the average. -/
def contribution (y : Fin n) : ℂ :=
  ∑ x, (S.index ⟨y,x⟩ : ℂ) * P.transferTerm j (S.label ⟨y,x⟩)

theorem average (hq : P.Comparison) :
    (P.sums j).transferred = (n : ℂ)⁻¹ * ∑ y, S.contribution y := by
  change ∑ r, P.transferTerm j r = _
  have hf := S.fibre hq
  refine (Finset.sum_congr rfl fun r _ => hf r).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fintype.sum_sigma, contribution]

end Langlands.Endoscopy.Weighted.Unramified.SurvivingClasses

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CoveringLevi

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open CentralizerArrangement CentralizerArrangement.CoverCells
open CentralizerArrangement.CoverCells.Heights CentralizerArrangement.CoverCells.Heights.Measures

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
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable [∀ y, Fintype (J y)]

/-- Heights, a projection and quotient measures that serve all twists and
    all choices of transfer factors on the faces. -/
structure IntegralFamily (S : SurvivingClasses Q q J) (B₁ : ∀ y x, ClassChart B₀ y x)
    (Z : A.CoverCells D) where
  p : Space P.D →ₗ[F] Space Cv.cover
  projection : IsCoverLieProjection (Cv.πD ≫ Cv.d) C.model D.S p
  heights : Z.Heights
  measure : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))
  data : heights.Measures X₀ measure
  normalized : ClassChart.Normalized B₁ measure
  integral : ∀ δ, (data.descent S δ B₀).IntegralExpansion

namespace IntegralFamily

variable {V : TwistedUnit Q.R.space} {B₁ : ∀ y x, ClassChart B₀ y x}

omit [CharZero F] in
theorem ofOriginal [IsAffineHom M.X.hom]
    (h : HasExponentialDecomposition T i j) (hq : Q.Comparison) (Z : A.CoverCells D)
    (E : Fin n → TwistChart U V) (Y : ∀ y x, JordanPoint S (E y) (B₁ y x))
    (K : ∀ y x, Level (Y y x)) (hm : ∀ y x, CompactUnit (B₁ y x).orbit.dh)
    (ev : ∀ y x (O : OrbitPair S (E y) (B₁ y x)), (K y x).Evaluation Z O) :
    Nonempty (IntegralFamily S B₁ Z) := by
  obtain ⟨p, hp⟩ := D.exists_projection coverLieProjection
  have ha := ClassChart.agrees_of_standard D coverLieProjection B₁ hm
  obtain ⟨W, m, N, hn, hJ⟩ := original_expansion toralOrbitClosed coverLieProjection
    coverReduction_proof coverTorusMeasures h hq Z E B₁ Y K ha ev
  exact ⟨⟨p, hp, W, m, N, hn, hJ⟩⟩

variable (I : IntegralFamily S B₁ Z)

/-- The weighted value before multiplication by a transfer factor. -/
def total (c : X₀.I) : ℂ :=
  ∑ t, A.faceScalar t * (I.heights.rows X₀ t).row.term (I.data.row t) c

variable (R : PinnedAlignment S B₀ Δ)

theorem expansion : (R.descent I.data).IntegralExpansion := I.integral (fun _ => R.factor)

/-- Pull the refined sum back to the common index of rational orbits. -/
theorem sum_coefficient (y : Fin n) :
    letI := Fintype.ofFinite X₀.I
    S.contribution y = ∑ c, R.coefficient I.data y c * I.total c := by
  let _ := Fintype.ofFinite X₀.I
  rw [← Equiv.sum_comp (B₀.index y) (fun c => R.coefficient I.data y c * I.total c),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(R.descent I.data).component, I.expansion R, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold PinnedAlignment.coefficient
  rw [Equiv.symm_apply_apply, ← mul_assoc]
  rfl

theorem sum_matched (y : Fin n) :
    letI := Fintype.ofFinite X₀.I
    S.contribution y = (R.aligned.κ y : ℂ) * ∑ c, R.factor c * I.total c := by
  let _ := Fintype.ofFinite X₀.I
  rw [I.sum_coefficient R, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [R.coefficient_eq, mul_assoc]

/-- The actual transferred sum with a common factor-weighted sum and a
    scalar average over twists. -/
theorem transferred (hq : Q.Comparison) :
    letI := Fintype.ofFinite X₀.I
    (Q.sums q).transferred = ((n : ℂ)⁻¹ * ∑ y, (R.aligned.κ y : ℂ)) * ∑ c, R.factor c * I.total c := by
  let _ := Fintype.ofFinite X₀.I
  rw [S.average hq, mul_assoc, Finset.sum_mul]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun y _ => I.sum_matched R y)

variable [IsAffineHom M.X.hom]

variable (E : WeightedMotion Z) (y : Fin n) (hm : ∀ x, CompactUnit (B₁ y x).orbit.dh)
  {c c' : X₀.I} (b : rationalPoints Cv.leviSc)
  (hb : rationalPoints.map Cv.iR b • E.motion.φ (X₀.image c) = X₀.image c')

omit [CharZero F] [IsAffineHom M.X.hom] in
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
  obtain ⟨f, hf⟩ := I.data.eval_faces (fun _ _ => 0) cellFace toralOrbitClosed c
  obtain ⟨f', hf'⟩ := I.data.eval_faces (fun _ _ => 0) cellFace toralOrbitClosed c'
  have h := E.motion.integral _ hb (I.measure_motion E y hm b hb) f.weight f'.weight
    (fun g => by rw [hf', hf, E.weight])
  exact f'.integral.symm.trans (h.trans f.integral)

end IntegralFamily
end Langlands.Endoscopy.Weighted.CoveringLevi
