import Langlands.Endoscopy.Weighted.LeviIntegralFamily
import Langlands.Endoscopy.Weighted.PinnedAdjointAction

/-! # Cancellation of the weighted covering Levi transfer by compact conjugation -/

noncomputable section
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

namespace PinnedAlignment

variable (R : PinnedAlignment S B₀ Δ)
  {N₀ : DiagramPinned F (SeparableClosure F)} {H₀ : LocalFieldIntegralModel F N₀.group}

/-- The common adjoint quotient on the integral models with its pinned
    standard Levi and the identification on generic fibres. -/
structure AdjointSquare (D : Cv.TorusModel) (N₀ : DiagramPinned F (SeparableClosure F))
    (H₀ : LocalFieldIntegralModel F N₀.group) where
  ambient : DiagramPinned F (SeparableClosure F)
  ν : ambient.datum.Y
  levi : DiagramStandardFace ambient M₀ ν
  dominant : ∀ i ∈ ambient.datum.simple, 0 ≤ ambient.datum.datum.root' i ν
  adj : DiagramAdjointMap ambient N₀
  chamber : N₀.RationalChamber
  quotient : CoverLieMotion.CommonAdjoint D.hom H₀
  commutes : Cv.iR ≫ (Cv.πD ≫ Cv.d) ≫ quotient.p = R.iso.hom ≫ levi.incl ≫ adj.π

namespace AdjointSquare

variable {R} (U₀ : R.AdjointSquare D N₀ H₀)

abbrev cover := U₀.adj.cover U₀.levi U₀.chamber
abbrev face : U₀.cover.Face := U₀.adj.face U₀.levi U₀.chamber U₀.dominant

theorem isogeny : IsCentralIsogeny ((Cv.πD ≫ Cv.d) ≫ U₀.quotient.p) := by
  have hs := Cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  have hq := U₀.quotient.cover.fieldQuotient (Spec.algebraMap ↥𝒪[F] F)
  apply (isCentralIsogeny_iso_comp_iff _ D.S.genericIso).mp
  rw [← (D.hom.comp U₀.quotient.q).generic_comm]
  exact (hq.isCentralIsogeny (IsSemisimple.of_iso D.S.genericIso hs)).comp_iso H₀.genericIso

theorem lifted : Nonempty (U₀.quotient.TorusLift (L.l ≫ L.p) N₀.pin.inclusion) := by
  obtain ⟨U, f, l, hf, hs, hl⟩ := U₀.adj.through_levi U₀.levi
  refine ⟨⟨U, f, hf, hs, l ≫ R.iso.inv ≫ Cv.πR, ?_⟩⟩
  have hx := congrArg (fun u => u ≫ U₀.quotient.p) Cv.leviMap
  simp only [Category.assoc] at hx
  have hy := U₀.commutes
  simp only [Category.assoc] at hy
  simp only [Category.assoc, hx, hy, Iso.inv_hom_id_assoc, hl]

theorem compatibility (Y : Space Cv.leviSc) :
    Lie.targetMapLinear ((Cv.πD ≫ Cv.d) ≫ U₀.quotient.p) F (Lie.targetMapLieHom Cv.iR F Y) =
      U₀.cover.differential (R.vector Y) := by
  change Lie.targetMapLinear _ F (Lie.targetMapLinear Cv.iR F Y) =
    Lie.targetMapLinear (U₀.levi.incl ≫ U₀.adj.π) F (Lie.targetMapLinear R.iso.hom F Y)
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, U₀.commutes,
    Lie.targetMapLinear_comp, LinearMap.comp_apply]

/-- A rational orbit match in the adjoint Lie algebra is enough to
    correct the covering motion by a rational element of the common Levi. -/
theorem action (Z : A.CoverCells D) (g : N₀.integralPoints H₀) :
    ∃ E : WeightedMotion Z, ∀ c c', g.val • U₀.cover.differential (R.point c) ∈
      orbit U₀.cover.rationalImage (U₀.cover.differential (R.point c')) →
      ∃ a : rationalPoints Cv.leviSc,
        rationalPoints.map Cv.iR a • E.motion.φ (X₀.image c) = X₀.image c' := by
  obtain ⟨z, hz⟩ := g.property.1
  have htor : H₀.integralPointMap z ∈ (rationalPoints.map N₀.pin.inclusion).range :=
    hz.symm ▸ g.property.2
  have he := U₀.quotient.fixes z U₀.lifted.some _ A.V.centralizer htor
  refine ⟨weightedMotion U₀.quotient z Z he, ?_⟩
  rintro c c' ⟨⟨_, b, rfl⟩, hb⟩
  obtain ⟨a, rfl⟩ := (rationalPoints.mapEquiv R.iso).surjective b
  refine ⟨a⁻¹, ?_⟩
  rw [map_inv, inv_smul_eq_iff]
  change (U₀.quotient.motion z).φ (Lie.targetMapLieHom Cv.iR F (X₀.point c)) =
    rationalPoints.map Cv.iR a • Lie.targetMapLieHom Cv.iR F (X₀.point c')
  rw [LeviDescentActual.smul_targetMapLieHom]
  apply LiePinnedCover.injective_of_semisimple
    Cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple U₀.isogeny
  rw [U₀.quotient.differential, U₀.compatibility, U₀.compatibility, hz]
  change g.val • U₀.cover.differential (R.point c) =
    U₀.cover.differential (Lie.targetMapLieHom R.iso.hom F (a • X₀.point c'))
  rw [← LeviDescentActual.smul_targetMapLieHom, U₀.cover.differential_smul]
  exact hb.symm

variable [IsAffine N₀.group.X.left] [IsAffineHom M.X.hom] [IsAffine M₀.group.X.left]
  [∀ y, Fintype (J y)]
  {B₁ : ∀ y x, ClassChart B₀ y x} (I : IntegralFamily S B₁ Z)
  {O : LocalField.TopologicalData F Δ.L} (T₁ : LiePinnedIntegral O N₀ H₀)
  {y : Fin n} (B₂ : R.ShiftedMatch y) (hm : ∀ x, CompactUnit (B₁ y x).orbit.dh)

/-- A common permutation for the Lie factors, the group coefficients on
    all twists and the original weighted integrals. -/
structure Transformation (g : N₀.integralPoints H₀) (e : Equiv.Perm X₀.I) : Prop where
  orbit_map : ∀ c, g.val • U₀.cover.differential (R.point c) ∈
    orbit U₀.cover.rationalImage (U₀.cover.differential (R.point (e c)))
  lie : ∀ c, R.factor (e c) = (Δ.multiplier U₀.cover T₁ g : ℂ) * R.factor c
  group : ∀ c y', R.coefficient I.data y' (e c) =
    (Δ.multiplier U₀.cover T₁ g : ℂ) * R.coefficient I.data y' c
  weighted : ∀ c, I.total (e c) = I.total c

include B₂ hm in
theorem transforms (g : N₀.integralPoints H₀) :
    ∃ e : Equiv.Perm X₀.I, U₀.Transformation I T₁ g e := by
  obtain ⟨E, hE⟩ := U₀.action Z g
  obtain ⟨e, he⟩ := B₂.permutes I.data U₀.cover T₁ U₀.face g
  refine ⟨e, fun c => (he c).1, fun c => (he c).2.1, fun c => (he c).2.2, fun c => ?_⟩
  obtain ⟨b, hb⟩ := hE c (e c) (he c).1
  exact I.total_eq E y hm b hb

open Nonstandard LocalDuality GaloisPointComparison LocalGalois LocalGalois.Separable

variable (hf : HasDiagramFirstRoots Δ.C (Δ.R.point Δ.m.ε) Δ.q.s)
  (hr : ∃ σ ∈ separableInertia F, (pinningStar B₂.shift.h.pin σ).val ≠ 1)

include hm hf hr in
theorem ramified :
    ∃ (g : N₀.integralPoints H₀) (e : Equiv.Perm X₀.I), Δ.multiplier U₀.cover T₁ g ≠ 1 ∧
      U₀.Transformation I T₁ g e ∧ ∀ c, e c ≠ c := by
  have hn := B₂.nontrivial U₀.cover T₁ hf hr
  obtain ⟨g, hg⟩ : ∃ g, Δ.multiplier U₀.cover T₁ g ≠ 1 := by
    by_contra! h
    exact hn (MonoidHom.ext h)
  obtain ⟨e, he⟩ := U₀.transforms I T₁ B₂ hm g
  refine ⟨g, e, hg, he, fun c hc => ?_⟩
  have hχ := he.lie c
  rw [hc] at hχ
  exact hg (Units.ext (mul_right_cancel₀ (B₂.nonzero c) (hχ.symm.trans (one_mul _).symm)))

include U₀ T₁ hm hf hr in
/-- Cancellation takes place in the sum of the weighted totals, without
    any assertion of a change of variables separately on each face. -/
theorem weighted_zero :
    letI := Fintype.ofFinite X₀.I
    ∑ c, R.factor c * I.total c = 0 := by
  let _ := Fintype.ofFinite X₀.I
  obtain ⟨g, e, hg, he, _⟩ := U₀.ramified I T₁ B₂ hm hf hr
  let z := (Δ.multiplier U₀.cover T₁ g : ℂ)
  have hz : z ≠ 1 := fun h => hg (Units.ext h)
  have hs : (∑ c, R.factor c * I.total c) = z * (∑ c, R.factor c * I.total c) := by
    refine (Equiv.sum_comp e (fun c => R.factor c * I.total c)).symm.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [he.lie, he.weighted, mul_assoc]
  have he' : (z - 1) * (∑ c, R.factor c * I.total c) = 0 := by
    rw [sub_mul, one_mul, ← hs, sub_self]
  exact (mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr hz)

include U₀ I T₁ hm hf hr in
theorem twist_zero (y' : Fin n) : S.contribution y' = 0 := by
  rw [I.sum_matched R, U₀.weighted_zero I T₁ B₂ hm hf hr, mul_zero]

include U₀ I T₁ hm hf hr in
theorem transferred_zero (hq : Q.Comparison) : (Q.sums q).transferred = 0 := by
  rw [I.transferred R hq, U₀.weighted_zero I T₁ B₂ hm hf hr, mul_zero]

end AdjointSquare
end PinnedAlignment
end Langlands.Endoscopy.Weighted.CoveringLevi
