import Langlands.Endoscopy.MW.AlignedNorm
import Langlands.Endoscopy.MW.DualNormProof
import Langlands.Endoscopy.MW.DualTorusActionProof
import Langlands.Endoscopy.MW.MatrixFixedTorusProof
import Langlands.Endoscopy.MW.LatticeNormProof
import Langlands.Endoscopy.MW.PinnedTwistProof

/-! # Constructing the lattice norm from an aligned pair of matrix representations -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality Data Parameter GaloisPointComparison DualNorm
universe u

attribute [local instance] SplitPinning.towerAffine
set_option backward.isDefEq.respectTransparency false

namespace AlignedNorm

private theorem invariant (P Q : BasedDatum.{0,0,0}) (b : P.datum.Aut) (j : torus Q ⟶ torus P)
    (h : ∀ ν : cocharacterLattice (torus P), (∃ ν₀ : cocharacterLattice (torus Q), ν₀ ≫ j = ν) ↔
      ν ≫ (dualTorusAut P b).hom = ν) (x : P.X) :
    (∃ y, DualNorm.push P Q j y = x) ↔ b.weightEquiv x = x := by
  have he := h (cocharEquiv ℂ P.datum.flip x)
  rw [(dualTorusAction.1 P b).2.1, (cocharEquiv ℂ P.datum.flip).injective.eq_iff] at he
  rw [← he]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, ((dualNorm.1 P Q j).1 y).symm⟩
  · rintro ⟨ν, hν⟩
    obtain ⟨y, rfl⟩ := (cocharEquiv ℂ Q.datum.flip).surjective ν
    exact ⟨y, (cocharEquiv ℂ P.datum.flip).injective (((dualNorm.1 P Q j).1 y).trans hν)⟩

private theorem embedding (P Q : BasedDatum.{0,0,0}) (b : P.datum.Aut)
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    (A : TorusMatrix P L.n) (B : TorusMatrix Q L.n)
    (hA : IsClosedSubgroup A) (hB : IsClosedSubgroup B) (h : A.rationalMatrix.range ≤ L.dual)
    (he : B.rationalMatrix.range = A.rationalMatrix.range ⊓ D.dual)
    (hr : ∀ t, D.s * A.atPoint t * D.s⁻¹ = A.atPoint (dualAction P b t)) :
    ∃ j : torus Q ⟶ torus P, IsClosedSubgroup (CommGroupScheme.groupHom j) ∧
      CommGroupScheme.groupHom j ≫ A = B ∧ Function.Injective (DualNorm.push P Q j) ∧
      ∀ x, (∃ y, DualNorm.push P Q j y = x) ↔ b.weightEquiv x = x := by
  have hr' (t : rationalPoints (torus P).toGrp) : D.s * A.rationalMatrix t * D.s⁻¹ =
      A.rationalMatrix (rationalPoints.map (CommGroupScheme.groupHom (dualTorusAut P b).hom) t) := by
    obtain ⟨z, rfl⟩ := (dualTorusSections P).surjective t
    exact (hr z).trans (congrArg A.rationalMatrix ((dualTorusAction.1 P b).2.2 z).symm)
  obtain ⟨j, hc, hm, hj, _, hi⟩ := matrixFixedTorus D (complexPin P).isSplitTorus
    (complexPin Q).isSplitTorus A B (dualTorusAut P b) hA hB h he hr'
  exact ⟨j, hc, hj, (dualNorm.1 P Q j).2.1 hm, invariant P Q b j hi⟩

private theorem matrices (P Q : BasedDatum.{0,0,0}) {n : ℕ}
    (A : TorusMatrix P n) (B : TorusMatrix Q n) (j : torus Q ⟶ torus P)
    (hj : CommGroupScheme.groupHom j ≫ A = B) (t : DualTorus Q) (s : DualTorus P)
    (h : dualTorusSections Q t ≫ (CommGroupScheme.groupHom j).hom.hom =
      dualTorusSections P s) : B.atPoint t = A.atPoint s := by
  have hb : A.restrict (CommGroupScheme.groupHom j) = B := hj
  unfold TorusMatrix.atPoint
  rw [← hb, MatrixRepresentation.rationalMatrix_restrict, h]

end AlignedNorm

/-- The norm chart with the specified dual embedding and inverse twist. -/
theorem alignedNorm : AlignedNormStatement.{u} := by
  intro F _ _ G H _ _ _ d d' θ W _ _ L a D A B hA hB h he hr
  let P := pinningDatum d
  let Q := pinningDatum d'
  let u := d.toSplitPinning.isoOfBasedRootDatumAut (pinnedTwist d θ)
  obtain ⟨j, hc, hj, hm, hi⟩ := AlignedNorm.embedding P Q ((pinnedTwist d θ)⁻¹).val D A B hA hB h he hr
  obtain ⟨e, hedge⟩ := ((pinnedTwist_spec G d θ).1 _).mpr rfl
  obtain ⟨hw, ht⟩ := dualTorusAction.2.2 d θ
  let N : LatticeNorm d.toSplitPinning d'.toSplitPinning
      ((baseChange (baseMap F (AlgebraicClosure F))).mapIso θ) :=
    { e := e
      a := u
      pinned := hedge.symm
      f := DualNorm.push P Q j
      invariants := ⟨hm, fun χ => (hi χ).trans (iff_of_eq (congrArg (· = χ) (hw χ)))⟩ }
  refine ⟨⟨j, hc, hj, N, rfl, (dualNorm.1 P Q j).1, ?_, ht⟩⟩
  have hf := (((latticeNorm (G := baseChanged F (AlgebraicClosure F) G)
    (H := baseChanged F (AlgebraicClosure F) H)
    (α := (baseChange (baseMap F (AlgebraicClosure F))).mapIso θ)).1 N).1 N.chart.ξ).mp rfl
  intro t
  exact AlignedNorm.matrices P Q A B j hj t _
    ((dualNorm.2 d d' j N.chart.ξ (fun χ => DFunLike.congr_fun hf χ)).2 t)

end Langlands.Endoscopy.MW
