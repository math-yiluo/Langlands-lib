import Langlands.Endoscopy.Weighted.OrdinaryProjectionGalois
import Langlands.Endoscopy.LieTrace.OrdinaryRegularBase

/-! # Aligning the two pinnings in the local ordinary rows -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel StableOrbit Weighted.GeometricLie
open HarmonicAnalysis Nonstandard Nonstandard.PrescribedDiagrams.Realization
open FullLevi FullLevi.CoordinateModel OrdinaryContext
open scoped ValuativeRel _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie
  Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H} {D : OrdinaryData G H}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsAlgClosure F K]

namespace OrdinaryContext.RowModels

variable {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms (pinningDatum C.pinS).datum (pinningDatum C.pinS).base}
  {d : Langlands.Ngo.PointedDatum (pinningDatum C.pinS) ρG}
  {π : UnramifiedQuotient F Γ} {φ : SeparableClosure F ≃ₐ[F] K}
  {hd : RealizesPointed (C := C) d π φ} {hp : C.HasPinnedDualGroups}
  {M : IntegralModel ↥𝒪[F] F G} {N : IntegralModel ↥𝒪[F] F H}
  {hM : IsReductive M.group} {hN : IsReductive N.group}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters (pinningDatum C.pinS)}
  {es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H}
  (R : RowModels hd hp hM hN e es)

/-- A single projection serves all parameters of the ambient family. -/
def projection : PinnedProjection φ C.sc C.pinSC R.ambient.levi.P R.U.r := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  exact Classical.choice (PinnedProjection.nonempty φ C.sc C.pinSC R.ambient.levi.P R.U.r)

/-- The projection induces a Galois compatible cover alignment for the
corrected representatives of the local model. -/
def alignment : R.U.CoverAlignment φ C.sc C.pinSC where
  m := R.projection.m
  M := R.projection.correction
  points := R.projection.correction_points
  galois σ := R.projection.galois σ C.split.2.2 (R.ambient.levi.levi.pinned _).based
  central σ := R.projection.central σ C.split.2.2 (R.ambient.levi.levi.pinned _) (R.U.invariant _)

theorem alignment_pairing : MatchesPairing (C := C) (R := R.ambient) R.alignment :=
  fun j i => R.projection.M.pairing j i

/-- The image classes and all absolute transfer factors agree with the
parameter diagram at the rank bound for regular reduction. -/
theorem classParameters {n : ℕ} (hr : Module.finrank ℤ (pinningDatum C.pinS).X ≤ n)
    (hb : ordinaryRegularBound n < ringChar (LocalField.ResidueField F))
    (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g) (hu : ∀ σ, C.u σ = 1)
    (hn : ∀ y x, D.image y x → x ∈ hyperspecialLattice M → lieDiscriminantFactor F x = 1 →
      D.Δ y x = 1) : OrdinaryClassParameters R.data K D :=
  R.classParameters_of_alignment hr hb R.alignment R.alignment_pairing h ht hu hn

/-- For arbitrary transversals, identify both systems of weighted classes
with the prescribed normalized orbital integrals up to one positive scalar. -/
theorem rows {n : ℕ} (hr : Module.finrank ℤ (pinningDatum C.pinS).X ≤ n)
    (hb : ordinaryRegularBound n < ringChar (LocalField.ResidueField F))
    (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g) (hu : ∀ σ, C.u σ = 1)
    (hn : ∀ y x, D.image y x → x ∈ hyperspecialLattice M → lieDiscriminantFactor F x = 1 →
      D.Δ y x = 1) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ)
    (hP : P.dg.val (M.integralPoints : Set (rationalPoints G)) = 1)
    (hQ : Q.dg.val (N.integralPoints : Set (rationalPoints H)) = 1)
    (hPQ : ∀ y x, D.image y x → OrdinaryMeasuresCorrespond C P Q y x)
    (f : SchwartzBruhat (Space G)) (u : SchwartzBruhat (Space H))
    (hf : f.val = (hyperspecialLattice M).indicator 1)
    (hu' : u.val = (hyperspecialLattice N).indicator 1) :
    OrdinaryRows (K := K) D P Q f u d R.data :=
  ordinaryRows_of_classParameters (C := C) R.data R.good
    (R.classParameters hr hb h ht hu hn) P Q hP hQ hPQ f u hf hu'

end OrdinaryContext.RowModels
end Langlands.Endoscopy.LieTrace
