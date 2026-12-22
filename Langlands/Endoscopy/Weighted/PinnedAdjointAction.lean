import Langlands.Endoscopy.Weighted.FixedTorusHeight
import Langlands.Endoscopy.Weighted.CoverTorusLift
import Langlands.Endoscopy.Weighted.PinnedWeightedCancellation
import Langlands.GroupScheme.CentralIsogeny.TorusLift
import Langlands.GroupScheme.Rational.NumberFieldTypeE7QuadraticSplittingReduction

/-! # The adjoint torus action on the covering integral -/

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

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

namespace DiagramAdjointMap

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {P N M : DiagramPinned F K} {ν : P.datum.Y} (A : DiagramAdjointMap P N)
  (D : DiagramStandardFace P M ν)

/-- A flat local lift of the adjoint pinned torus already lands in the
    standard Levi of the covering group. -/
theorem through_levi :
    ∃ (U : GroupScheme (Spec (CommRingCat.of F))) (f : U ⟶ N.pin.torus.toGrp) (l : U ⟶ M.group),
      Flat f.hom.hom.left ∧ Surjective f.hom.hom.left ∧
      l ≫ D.incl ≫ A.π = f ≫ N.pin.inclusion := by
  have ht : IsTorus N.pin.torus.toGrp := ⟨K, inferInstance, inferInstance, N.pin.isSplitTorus⟩
  obtain ⟨T, a, f, _, _, hf, ha⟩ := A.isogeny.exists_isogeny_torus_lift N.pin.torus N.pin.inclusion
    ht N.closed_torus
  have he : (CommGroupScheme.groupHom D.cochar ≫ P.pin.inclusion) ≫ A.π =
      CommGroupScheme.groupHom (D.cochar ≫ A.torus) ≫ N.pin.inclusion := by
    rw [Category.assoc, A.square, ← Category.assoc]
    rfl
  have hle : SubgroupFunctor.range a ≤
      Dynamic.centralizer (CommGroupScheme.groupHom D.cochar ≫ P.pin.inclusion) := by
    rw [← torusCentralizer_gm_eq_dynamicCentralizer, ← A.isogeny.torusCentralizer_comap
      isSplitTorus_gm.isTorus, he, torusCentralizer_gm_eq_dynamicCentralizer]
    apply (SubgroupFunctor.range_comp_le_iff _ _ _).mp
    rw [ha]
    exact (SubgroupFunctor.range_comp_le _ _).trans
      (range_le_centralizer_groupHom_comp N.pin.inclusion (D.cochar ≫ A.torus))
  refine ⟨T.toGrp, f, D.centralizer.liftOfLE a hle, hf.2.1, hf.2.2, ?_⟩
  rw [← Category.assoc, D.centralizer.liftOfLE_comp, ha]

end DiagramAdjointMap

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

namespace PinnedAlignment

variable (R : PinnedAlignment S B₀ Δ)
  {N₀ : DiagramPinned F (SeparableClosure F)}
  {H₀ : LocalFieldIntegralModel F N₀.group} (U₀ : Δ.AdjointModel N₀ H₀)

/-- A common integral adjoint quotient whose restriction to the
    covering Levi agrees with the pinned diagram. -/
structure AdjointSquare (D : Cv.TorusModel) where
  quotient : CoverLieMotion.CommonAdjoint D.hom H₀
  commutes : Cv.iR ≫ (Cv.πD ≫ Cv.d) ≫ quotient.p = R.iso.hom ≫ U₀.levi.incl ≫ U₀.adj.π

namespace AdjointSquare

variable {R U₀} (B₂ : R.AdjointSquare U₀ D)

theorem isogeny : IsCentralIsogeny ((Cv.πD ≫ Cv.d) ≫ B₂.quotient.p) := by
  have hs := Cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  have hq := B₂.quotient.cover.fieldQuotient (Spec.algebraMap ↥𝒪[F] F)
  apply (isCentralIsogeny_iso_comp_iff _ D.S.genericIso).mp
  rw [← (D.hom.comp B₂.quotient.q).generic_comm]
  exact (hq.isCentralIsogeny (IsSemisimple.of_iso D.S.genericIso hs)).comp_iso H₀.genericIso

theorem lifted : Nonempty (B₂.quotient.TorusLift (L.l ≫ L.p) N₀.pin.inclusion) := by
  obtain ⟨U, f, l, hf, hs, hl⟩ := U₀.adj.through_levi U₀.levi
  refine ⟨⟨U, f, hf, hs, l ≫ R.iso.inv ≫ Cv.πR, ?_⟩⟩
  have hx := congrArg (fun u => u ≫ B₂.quotient.p) Cv.leviMap
  simp only [Category.assoc] at hx
  have hy := B₂.commutes
  simp only [Category.assoc] at hy
  simp only [Category.assoc, hx, hy, Iso.inv_hom_id_assoc, hl]

theorem compatibility (Y : Space Cv.leviSc) :
    Lie.targetMapLinear ((Cv.πD ≫ Cv.d) ≫ B₂.quotient.p) F (Lie.targetMapLieHom Cv.iR F Y) =
      U₀.cover.differential (R.vector Y) := by
  change Lie.targetMapLinear _ F (Lie.targetMapLinear Cv.iR F Y) =
    Lie.targetMapLinear (U₀.levi.incl ≫ U₀.adj.π) F (Lie.targetMapLinear R.iso.hom F Y)
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, B₂.commutes,
    Lie.targetMapLinear_comp, LinearMap.comp_apply]

variable [IsAffine N₀.group.X.left]

include B₂ in
/-- The adjoint element acts on the covering integral and on the pinned
    Lie algebra through the same automorphism of the common Levi. -/
theorem action (Z : A.CoverCells D) (g : N₀.integralPoints H₀) :
    Nonempty (R.CompactAction U₀.cover g Z) := by
  obtain ⟨z, hz⟩ := g.property.1
  have htor : H₀.integralPointMap z ∈ (rationalPoints.map N₀.pin.inclusion).range :=
    hz.symm ▸ g.property.2
  have he := B₂.quotient.fixes z B₂.lifted.some _ A.V.centralizer htor
  refine ⟨⟨weightedMotion B₂.quotient z Z he, ?_⟩⟩
  intro Y
  let Y₁ := Δ.m.coverTorusConjugation Δ.c Δ.q Δ.h Δ.J Δ.Z U₀.cover.levi U₀.coordinates g (R.vector Y)
  obtain ⟨Y', hY'⟩ := (Lie.targetEquiv R.iso F).surjective Y₁
  change R.vector Y' = Y₁ at hY'
  have hY : U₀.cover.differential (R.vector Y') = g.val • U₀.cover.differential (R.vector Y) := by
    rw [hY']
    exact Δ.m.differential_torusConjugation Δ.c Δ.q Δ.h Δ.J Δ.Z U₀.cover U₀.face
      U₀.coordinates g (R.vector Y)
  refine ⟨Y', ?_, hY⟩
  apply LiePinnedCover.injective_of_semisimple
    Cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple B₂.isogeny
  exact (B₂.quotient.differential z (Lie.targetMapLieHom Cv.iR F Y)).trans (by
    rw [B₂.compatibility, B₂.compatibility, hz, hY])

open Langlands.LinearAlgebra.RootDatumEllipticDescent Langlands.Ngo
open Nonstandard LocalDuality GaloisPointComparison Ramification.Local LocalGalois LocalGalois.Separable

universe u
variable {D₀ K B₃ : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E₀ : Type u} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  {S₀ : EllipticRootBase D₀ K B₃ Γ E₀} {Y : EllipticRootFamily S₀}
  {q₀ : S₀.Lift} {L₀ : S₀.Bar}

include B₂ in
theorem ramified [IsAffineHom M.X.hom] [IsAffine M₀.group.X.left] [∀ y, Fintype (J y)]
    {B₁ : ∀ y x, ClassChart B₀ y x} (I : R.IntegralFamily B₁ Z) {y : Fin n}
    (h : R.ShiftedMatch y) (hm : ∀ x, CompactUnit (B₁ y x).orbit.dh)
    (hq : Q.Comparison) (A₀ : Δ.InducedTorus Y q₀ L₀)
    (hr : ∃ σ ∈ separableInertia F, (pinningStar h.shift.h.pin σ).val ≠ 1) :
    (Q.sums q).transferred = 0 :=
  I.ramified h U₀ hm hq A₀ hr (B₂.action Z)

end AdjointSquare
end PinnedAlignment
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
