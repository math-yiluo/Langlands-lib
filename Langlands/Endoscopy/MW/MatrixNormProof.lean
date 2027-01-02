import Langlands.Endoscopy.MW.MatrixNorm
import Langlands.Endoscopy.MW.MatrixAlignmentProof
import Langlands.Endoscopy.MW.AlignedNormProof
import Langlands.Endoscopy.MW.MatrixTripletProof

/-! # Construction of the norm in a matrix chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open private Langlands.Endoscopy.MW.MatrixAlignment.maximal
  Langlands.Endoscopy.MW.MatrixAlignment.conjugate from Langlands.Endoscopy.MW.MatrixAlignmentProof

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality Data Parameter SimultaneousTransfer TransferFactor
attribute [local instance] geometricAffine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace MatrixNorm

private theorem torus_action {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
    (P : SplitPinning G) (b : P.Iso P) (t : rationalPoints P.torus.toGrp) :
    rationalPoints.map b.groupIso.hom (rationalPoints.map P.inclusion t) =
      rationalPoints.map P.inclusion (rationalPoints.map (CommGroupScheme.groupHom b.torusIso.hom) t) := by
  simp only [rationalPoints.map_apply]
  rw [Category.assoc, ← Grp.comp_hom_hom, b.square, Grp.comp_hom_hom, ← Category.assoc]

private theorem locate {n : ℕ} {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
    (P : SplitPinning G) (b : P.Iso P) (R : MatrixRepresentation G (Fin n))
    (hR : IsClosedSubgroup R) (s z : ComplexGL n) (hs : s * z⁻¹ ∈ R.rationalMatrix.range)
    (hz : ∀ p, z * R.rationalMatrix p * z⁻¹ = R.rationalMatrix (rationalPoints.map b.groupIso.hom p))
    (x : rationalPoints G)
    (ha : ∀ t, s * ((R.restrict (G.innerIso x).hom).restrict P.inclusion).rationalMatrix t * s⁻¹ =
      ((R.restrict (G.innerIso x).hom).restrict P.inclusion).rationalMatrix
        (rationalPoints.map (CommGroupScheme.groupHom b.torusIso.hom) t)) :
    ∃ t, (R.rationalMatrix x)⁻¹ * s * R.rationalMatrix x =
      (R.restrict P.inclusion).rationalMatrix t * z := by
  let X := R.rationalMatrix x
  let A := R.restrict P.inclusion
  let δ := X⁻¹ * s * X * z⁻¹
  have hδ : δ ∈ R.rationalMatrix.range := by
    have he : δ = X⁻¹ * (s * z⁻¹) * R.rationalMatrix (rationalPoints.map b.groupIso.hom x) := by
      rw [← hz]; unfold δ X; group
    rw [he]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ ⟨x, rfl⟩) hs) ⟨_, rfl⟩
  have hc : δ ∈ Subgroup.centralizer (A.rationalMatrix.range : Set _) := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨w, rfl⟩
    obtain ⟨t, rfl⟩ := (rationalPoints.mapEquiv (CartanConjugacyDensity.groupIso b.torusIso)).surjective w
    let t' := rationalPoints.map (CommGroupScheme.groupHom b.torusIso.hom) t
    change A.rationalMatrix t' * δ = δ * A.rationalMatrix t'
    have h₁ : z * A.rationalMatrix t * z⁻¹ = A.rationalMatrix t' := by
      dsimp only [A]
      rw [MatrixRepresentation.rationalMatrix_restrict, hz,
        MatrixRepresentation.rationalMatrix_restrict]
      exact congrArg R.rationalMatrix (torus_action P b t)
    have h₂ : s * (X * A.rationalMatrix t * X⁻¹) * s⁻¹ = X * A.rationalMatrix t' * X⁻¹ := by
      have he := ha t
      rw [MatrixRepresentation.rationalMatrix_restrict, Langlands.Endoscopy.MW.MatrixAlignment.conjugate,
        MatrixRepresentation.rationalMatrix_restrict, Langlands.Endoscopy.MW.MatrixAlignment.conjugate] at he
      dsimp only [A]
      rw [MatrixRepresentation.rationalMatrix_restrict, MatrixRepresentation.rationalMatrix_restrict]
      exact he
    calc
      _ = X⁻¹ * (X * A.rationalMatrix t' * X⁻¹) * s * X * z⁻¹ := by unfold δ; group
      _ = _ := by rw [← h₂, ← h₁]; unfold δ; group
  obtain ⟨t, ht⟩ := Langlands.Endoscopy.MW.MatrixAlignment.maximal P R hR
    (show δ ∈ R.rationalMatrix.range ⊓ Subgroup.centralizer (A.rationalMatrix.range : Set _) from
      ⟨hδ, hc⟩)
  exact ⟨t, (eq_mul_inv_iff_mul_eq.mp ht).symm⟩

variable {F : Type} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    (C : MatrixChart d ρ θ) {a : W → ComplexGL C.L.n} (D : EndoscopicDatum C.L a)
    (d' : GaloisPinningData F (AlgebraicClosure F) H)
    (S : MatrixRepresentation (DualGroup d') (Fin C.L.n))

private theorem construct (hS : IsClosedSubgroup S) (hs : S.rationalMatrix.range = D.dual) :
    Nonempty (MatrixNorm C D d' S) := by
  let U := pinningDatum d
  let a₀ := (pinnedTwist d θ)⁻¹
  let P := splitPinning (dualDatum U) ℂ
  let Q := splitPinning (dualDatum (pinningDatum d')) ℂ
  let b := P.isoOfBasedRootDatumAut (splitOuterEquiv (dualDatum U) ℂ (flipBased U.datum U.base a₀))
  have hz : ∀ p, C.L.twist * C.R.rationalMatrix p * C.L.twist⁻¹ =
      C.R.rationalMatrix (rationalPoints.map b.groupIso.hom p) := C.twist
  obtain ⟨x, -, hr, hA, hB, he, hc, ha⟩ := matrixAlignment D P Q C.R S b C.closed hS
    C.dual_eq.symm hs C.finite hz
  obtain ⟨t, ht⟩ := locate P b C.R C.closed D.s C.L.twist (C.dual_eq ▸ D.s_mem) hz x ha
  obtain ⟨s, rfl⟩ := (dualTorusSections U).surjective t
  rw [MatrixRepresentation.rationalMatrix_restrict] at ht
  let R' := C.R.restrict ((DualGroup d).innerIso x).hom
  let A := realizedTorus (P := U) R'
  have hsub : A.rationalMatrix.range ≤ C.L.dual := by
    rintro _ ⟨r, rfl⟩
    rw [← hr]
    exact ⟨_, (R'.rationalMatrix_restrict P.inclusion r).symm⟩
  have hact : ∀ v, D.s * A.atPoint v * D.s⁻¹ = A.atPoint (dualAction U a₀.val v) := by
    intro v
    unfold TorusMatrix.atPoint
    refine (ha (dualTorusSections U v)).trans ?_
    exact (R'.rationalMatrix_restrict P.inclusion _).trans
      ((congrArg R'.rationalMatrix ((torus_action P b (dualTorusSections U v)).symm.trans
        (dualPointAction_section U a₀ v))).trans
        (R'.rationalMatrix_restrict P.inclusion _).symm)
  obtain ⟨M⟩ := alignedNorm d d' θ D A (realizedTorus S) hA hB hsub he hact
  exact ⟨x, s, ht, hc, M⟩

end MatrixNorm

open MatrixNorm in
theorem matrixNorm : MatrixNormStatement := by
  intro F _ _ G H _ _ _ d θ W _ _ ρ C a D d' S hS hs
  refine ⟨construct C D d' S hS hs, ?_⟩
  intro M N j j' hj hj'
  let E : TwistedTransferFactor.DualChart N D := {
    jG := j
    jH := j'
    splitG := hj
    splitH := hj'
    g := (C.R.rationalMatrix M.x)⁻¹
    mem := by rw [C.dual_eq]; exact Subgroup.inv_mem _ ⟨M.x, rfl⟩
    s := M.s
    coordinate := by rw [inv_inv]; exact M.coordinate
    compatible := by
      intro v
      have hm := M.aligned.compatible v
      unfold TorusMatrix.atPoint realizedTorus at hm
      rw [MatrixRepresentation.rationalMatrix_restrict, MatrixRepresentation.rationalMatrix_restrict,
        Langlands.Endoscopy.MW.MatrixAlignment.conjugate] at hm
      change (C.R.rationalMatrix M.x)⁻¹ * S.rationalMatrix (dualSection (pinningDatum d') v) * _ = _
      rw [show S.rationalMatrix (dualSection (pinningDatum d') v) = _ from hm, inv_inv,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
      rfl
    twist := by
      intro t
      change C.L.twist * C.R.rationalMatrix (dualSection (pinningDatum d) t) * C.L.twist⁻¹ = _
      rw [C.twist]
      apply congrArg C.R.rationalMatrix
      exact (dualPointAction_section (pinningDatum d) (pinnedTwist d θ)⁻¹ t).trans
        (congrArg (dualSection (pinningDatum d)) (M.aligned.twist t)) }
  exact ⟨E, rfl, rfl, rfl, rfl⟩

end Langlands.Endoscopy.MW
