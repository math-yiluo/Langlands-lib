import Langlands.Endoscopy.Weighted.CoverWeightedMotion
import Langlands.Endoscopy.Weighted.InducedTorusInertia

/-! # Cancellation before separation into faces in the ramified case -/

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

variable [IsAffineHom M.X.hom]

namespace PinnedAlignment

variable (R : PinnedAlignment S B₀ Δ)
  {N₀ : DiagramPinned F (SeparableClosure F)} [IsAffine N₀.group.X.left]
  [IsAffine M₀.group.X.left] (V : LiePinnedCover M₀ N₀)
  {H₀ : LocalFieldIntegralModel F N₀.group} (g : N₀.integralPoints H₀)

/-- A lift of one integral torus element to the common covering group,
    inducing the given differential on the common Levi. -/
structure CompactAction (Z : A.CoverCells D) where
  E : WeightedMotion Z
  common : ∀ Y, ∃ Y',
    E.motion.φ (Lie.targetMapLieHom Cv.iR F Y) = Lie.targetMapLieHom Cv.iR F Y' ∧
    V.differential (R.vector Y') = g.val • V.differential (R.vector Y)

namespace CompactAction

variable {R V g} (B₂ : R.CompactAction V g Z)
  {c c' : X₀.I}
  (h : g.val • V.differential (R.point c) ∈ orbit V.rationalImage (V.differential (R.point c')))

omit [IsAffineHom M.X.hom] [IsAffine N₀.group.X.left] [IsAffine M₀.group.X.left] in
include h in
theorem correction : ∃ a : rationalPoints Cv.leviSc,
    rationalPoints.map Cv.iR a • B₂.E.motion.φ (X₀.image c) = X₀.image c' := by
  obtain ⟨Y, he, hY⟩ := B₂.common (X₀.point c)
  change V.differential (R.vector Y) = g.val • V.differential (R.point c) at hY
  rw [← hY, V.differential_mem_orbit_iff] at h
  obtain ⟨b, hb⟩ := h
  obtain ⟨a, ha⟩ := (rationalPoints.mapEquiv R.iso).surjective b⁻¹
  have hp : a • Y = X₀.point c' := by
    apply R.vector.injective
    change Lie.targetMapLieHom R.iso.hom F (a • Y) = R.point c'
    rw [← LeviDescentActual.smul_targetMapLieHom]
    change rationalPoints.map R.iso.hom a = b⁻¹ at ha
    change rationalPoints.map R.iso.hom a • R.vector Y = R.point c'
    change b • R.point c' = R.vector Y at hb
    rw [ha, ← hb, inv_smul_smul]
  refine ⟨a, ?_⟩
  change _ • B₂.E.motion.φ (Lie.targetMapLieHom Cv.iR F (X₀.point c)) =
    Lie.targetMapLieHom Cv.iR F (X₀.point c')
  rw [he, LeviDescentActual.smul_targetMapLieHom, hp]

end CompactAction

namespace IntegralFamily

variable {R} [∀ y, Fintype (J y)] {B₁ : ∀ y x, ClassChart B₀ y x} (I : R.IntegralFamily B₁ Z)

omit [IsAffineHom M.X.hom] [IsAffine M₀.group.X.left] in
/-- The covering sum with the face coefficients collected at each
    representative. The comparison scalar is still present on each twist. -/
theorem transferred (hq : Q.Comparison) :
    letI := Fintype.ofFinite X₀.I
    (Q.sums q).transferred = ∑ y, (n : ℂ)⁻¹ * (R.aligned.κ y : ℂ) *
      ∑ c, R.factor c * I.total c := by
  let _ := Fintype.ofFinite X₀.I
  have hG := (classDescentStatement (R.descent I.data) hq I.integral (R.expansion I.data)).1
  refine (LieDescentRow.sum_eq (R.descent I.data).scaled hG).trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  let W := (I.data.family (fun _ => R.factor)).W
  change ∑ t, ((n : ℂ)⁻¹ * (R.aligned.κ y : ℂ) * (W t).scalar) *
    (∑ c : X₀.I, R.factor c * (W t).D.term (W t).m c) = _
  simp only [total, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by
    dsimp [W]
    ring

variable {y : Fin n} (B₂ : R.ShiftedMatch y) (U₀ : Δ.AdjointModel N₀ H₀)
  (hm : ∀ x, CompactUnit (B₁ y x).orbit.dh)

include B₂ hm in
theorem weighted_zero (g : N₀.integralPoints H₀) (hg : U₀.character g ≠ 1)
    (E : R.CompactAction U₀.cover g Z) :
    letI := Fintype.ofFinite X₀.I
    ∑ c, R.factor c * I.total c = 0 := by
  let _ := Fintype.ofFinite X₀.I
  obtain ⟨e, he⟩ := B₂.permutes I.data U₀ g
  have hi (c : X₀.I) : I.total (e c) = I.total c := by
    obtain ⟨b, hb⟩ := E.correction (he c).1
    exact I.total_eq E.E y hm b hb
  let z := (U₀.character g : ℂ)
  have hz : z ≠ 1 := fun h => hg (Units.ext h)
  have hs : (∑ c, R.factor c * I.total c) = z * (∑ c, R.factor c * I.total c) := by
    refine (Equiv.sum_comp e (fun c => R.factor c * I.total c)).symm.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [(he c).2.1, hi, mul_assoc]
  have he' : (z - 1) * (∑ c, R.factor c * I.total c) = 0 := by
    rw [sub_mul, one_mul, ← hs, sub_self]
  exact (mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr hz)

include B₂ hm I in
theorem zero_of_character (hq : Q.Comparison)
    (h : ∃ g : N₀.integralPoints H₀, U₀.character g ≠ 1 ∧ Nonempty (R.CompactAction U₀.cover g Z)) :
    (Q.sums q).transferred = 0 := by
  obtain ⟨g, hg, ⟨E⟩⟩ := h
  rw [I.transferred hq, I.weighted_zero B₂ U₀ hm g hg E]
  simp

open Langlands.LinearAlgebra.RootDatumEllipticDescent Langlands.Ngo
open Nonstandard LocalDuality GaloisPointComparison Ramification.Local LocalGalois LocalGalois.Separable

universe u
variable {D₀ K B₃ : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E₀ : Type u} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  {S₀ : EllipticRootBase D₀ K B₃ Γ E₀} {Y : EllipticRootFamily S₀}
  {q₀ : S₀.Lift} {L₀ : S₀.Bar}

include B₂ hm I in
/-- For an induced torus the nontrivial multiplier follows from the
    inertia action on the barred pinning of the shifted class. -/
theorem ramified (hq : Q.Comparison) (A₀ : Δ.InducedTorus Y q₀ L₀)
    (hr : ∃ σ ∈ separableInertia F, (pinningStar B₂.shift.h.pin σ).val ≠ 1)
    (E : ∀ g : N₀.integralPoints H₀, Nonempty (R.CompactAction U₀.cover g Z)) :
    (Q.sums q).transferred = 0 := by
  obtain ⟨g, hg, _⟩ := A₀.detects U₀ B₂.shift.h B₂.identify B₂.barred hr
  exact I.zero_of_character B₂ U₀ hm hq ⟨g, hg, E g⟩

end IntegralFamily
end PinnedAlignment
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
