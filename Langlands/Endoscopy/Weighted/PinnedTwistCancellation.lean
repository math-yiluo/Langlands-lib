import Langlands.Endoscopy.Weighted.PinnedAdjointAction
import Langlands.Endoscopy.Weighted.PinnedComparisonData

/-! # Ramified transformation and cancellation on each twist -/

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

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

namespace PinnedComparisonData

variable (B₂ : PinnedComparisonData S B₀ Δ)
variable [∀ y, Fintype (J y)] {B₁ : ∀ y x, ClassChart B₀ y x}
  (I : B₂.alignment.IntegralFamily B₁ Z)

/-- The contribution of one twist with the component denominators cleared. -/
def contribution (y : Fin n) : ℂ :=
  ∑ x, (S.index ⟨y,x⟩ : ℂ) * Q.transferTerm q (S.label ⟨y,x⟩)

include I in
theorem sum_coefficient (y : Fin n) :
    letI := Fintype.ofFinite X₀.I
    contribution (S := S) y = ∑ c, B₂.alignment.coefficient I.data y c * I.total c := by
  let _ := Fintype.ofFinite X₀.I
  rw [← Equiv.sum_comp (B₀.index y) (fun c => B₂.alignment.coefficient I.data y c * I.total c),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(B₂.alignment.descent I.data).component, I.integral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold PinnedAlignment.coefficient
  rw [Equiv.symm_apply_apply, ← mul_assoc]
  rfl

include I in
theorem sum_matched (y : Fin n) :
    letI := Fintype.ofFinite X₀.I
    contribution (S := S) y = ((B₂.matched y).scalar : ℂ) *
      ∑ c, B₂.alignment.factor c * I.total c := by
  let _ := Fintype.ofFinite X₀.I
  rw [B₂.sum_coefficient I, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [PinnedAlignment.coefficient_eq, B₂.scalar, mul_assoc]

variable [IsAffineHom M.X.hom] [IsAffine M₀.group.X.left]
  {N₀ : DiagramPinned F (SeparableClosure F)} [IsAffine N₀.group.X.left]
  {H₀ : LocalFieldIntegralModel F N₀.group} {U₀ : Δ.AdjointModel N₀ H₀}
  (B₃ : B₂.alignment.AdjointSquare U₀ D) {y : Fin n} (h : B₂.alignment.ShiftedMatch y)
  (hm : ∀ x, CompactUnit (B₁ y x).orbit.dh)

/-- One permutation acts on all the group coefficients and preserves
    the weighted total over faces. -/
structure Transformation (g : N₀.integralPoints H₀) (e : Equiv.Perm X₀.I) : Prop where
  orbit_map : ∀ c, g.val • U₀.cover.differential (B₂.alignment.point c) ∈
    orbit U₀.cover.rationalImage (U₀.cover.differential (B₂.alignment.point (e c)))
  lie : ∀ c, B₂.alignment.factor (e c) = (U₀.character g : ℂ) * B₂.alignment.factor c
  group : ∀ c y', B₂.alignment.coefficient I.data y' (e c) =
    (U₀.character g : ℂ) * B₂.alignment.coefficient I.data y' c
  weighted : ∀ c, I.total (e c) = I.total c

include B₃ h hm in
theorem transforms (g : N₀.integralPoints H₀) :
    ∃ e : Equiv.Perm X₀.I, B₂.Transformation I (U₀ := U₀) g e := by
  obtain ⟨E⟩ := B₃.action Z g
  obtain ⟨e, he⟩ := h.permutes I.data U₀ g
  refine ⟨e, fun c => (he c).1, fun c => (he c).2.1, fun c => (he c).2.2, fun c => ?_⟩
  obtain ⟨b, hb⟩ := E.correction (he c).1
  exact I.total_eq E.E y hm b hb

open Langlands.LinearAlgebra.RootDatumEllipticDescent Langlands.Ngo
open Nonstandard LocalDuality GaloisPointComparison Ramification.Local LocalGalois LocalGalois.Separable

universe u
variable {D₀ K B₄ : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E₀ : Type u} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  {S₀ : EllipticRootBase D₀ K B₄ Γ E₀} {Y : EllipticRootFamily S₀}
  {q₀ : S₀.Lift} {L₀ : S₀.Bar}

include B₃ h hm in
/-- Nontrivial barred inertia gives a fixed-point-free permutation and
    the transformation identity on the whole pinned Lie algebra. -/
theorem ramified (A₀ : Δ.InducedTorus Y q₀ L₀)
    (hr : ∃ σ ∈ separableInertia F, (pinningStar h.shift.h.pin σ).val ≠ 1) :
    ∃ (g : N₀.integralPoints H₀) (e : Equiv.Perm X₀.I), U₀.character g ≠ 1 ∧
      B₂.Transformation I (U₀ := U₀) g e ∧ (∀ c, e c ≠ c) ∧
      ∀ Y' : Space M₀.group, Δ.orbit.rationalFactor
        (Δ.m.coverTorusConjugation Δ.c Δ.q Δ.h Δ.J Δ.Z U₀.cover.levi U₀.coordinates g Y') =
          (U₀.character g : ℂ) * Δ.orbit.rationalFactor Y' := by
  obtain ⟨g, hg, hg'⟩ := A₀.detects U₀ h.shift.h h.identify h.barred hr
  obtain ⟨e, he⟩ := B₂.transforms I B₃ h hm g
  refine ⟨g, e, hg, he, fun c hc => ?_, hg'⟩
  have hχ := he.lie c
  rw [hc] at hχ
  exact hg (Units.ext (mul_right_cancel₀ (h.nonzero c) (hχ.symm.trans (one_mul _).symm)))

include I B₃ h hm in
theorem twist_zero (A₀ : Δ.InducedTorus Y q₀ L₀)
    (hr : ∃ σ ∈ separableInertia F, (pinningStar h.shift.h.pin σ).val ≠ 1) (y' : Fin n) :
    contribution (S := S) y' = 0 := by
  let _ := Fintype.ofFinite X₀.I
  obtain ⟨g, e, hg, he, _⟩ := B₂.ramified I B₃ h hm A₀ hr
  let z := (U₀.character g : ℂ)
  have hz : z ≠ 1 := fun h₁ => hg (Units.ext h₁)
  have hs : contribution (S := S) y' = z * contribution (S := S) y' := by
    rw [B₂.sum_coefficient I, Finset.mul_sum]
    refine (Equiv.sum_comp e (fun c => B₂.alignment.coefficient I.data y' c * I.total c)).symm.trans ?_
    exact Finset.sum_congr rfl fun c _ => by rw [he.group, he.weighted, mul_assoc]
  have he' : (z - 1) * contribution (S := S) y' = 0 := by
    rw [sub_mul, one_mul, ← hs, sub_self]
  exact (mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr hz)

end PinnedComparisonData
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
