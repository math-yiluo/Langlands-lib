import Langlands.Endoscopy.Weighted.DiagramCartan
import Langlands.Endoscopy.Weighted.ProjectedToralPair

/-! # Projecting the character map of a twisted diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection
open scoped TensorProduct

variable {D L E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D L E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)

/-- The two central summands have zero component along every first root.
The second root factor is retained inside the orbit sum. -/
theorem DiagramAmbient.map_center (a : centralLattice H) (b : centralLattice G) :
    T.π (T.f (C.h a.val) + C.g b.val) ∈ centralLattice L := by
  rw [centralLattice, Submodule.mem_iInf]
  intro j
  obtain ⟨i, rfl⟩ := C.firstIndex.surjective j
  let y := C.e (C.h a.val) + b.val
  have hy : G.datum.root' (C.barredIndex i) y = 0 := by
    change G.datum.root' (C.barredIndex i) (C.e (C.h a.val) + b.val) = 0
    rw [map_add, ← C.second]
    have ha : a.val ∈ LinearMap.ker (H.datum.root' (C.secondIndex (P.matchRoot i))) :=
      (iInf_le (fun j => LinearMap.ker (H.datum.root' j)) (C.secondIndex (P.matchRoot i))) a.property
    have hb : b.val ∈ LinearMap.ker (G.datum.root' (C.barredIndex i)) :=
      (iInf_le (fun j => LinearMap.ker (G.datum.root' j)) (C.barredIndex i)) b.property
    rw [LinearMap.mem_ker] at ha hb
    rw [ha, hb, add_zero]
  have ht := (C.fixed (C.g y)).mp ⟨y, rfl⟩
  rw [LinearMap.mem_ker, ← C.lift, ← map_add, C.first, mul_comm, mul_smul]
  unfold diagramRootSum
  rw [Finset.smul_sum]
  suffices h : ∀ l : ℕ, (P.row i).secondRootFactor •
      D.datum.toLinearMap (D.datum.root (P.ambient i))
        ((diagramTwist (D := D) T.θ ^ l) (C.g y)) = 0 by
    rw [Finset.sum_eq_zero (fun l _ => h l), smul_zero]
  intro l
  rw [LinearEquiv.pow_apply, Function.iterate_fixed ht]
  rw [C.barred] at hy
  exact hy

/-- Pullback of any character killing the first center kills both
central summands of the barred torus. -/
theorem DiagramAmbient.transpose_centers
    {φ : L.X →+ H.X × Module.Dual ℤ (centralLattice G)} (hφ : IsDiagramTranspose C φ)
    (χ : L.X) (hχ : (centralPull L χ).1 = 0) :
    (centralPull H (φ χ).1).1 = 0 ∧ (φ χ).2 = 0 := by
  have hz (a : centralLattice H) (b : centralLattice G) :
      H.datum.toLinearMap (φ χ).1 a.val + (φ χ).2 b = 0 := by
    rw [← hφ]
    exact DFunLike.congr_fun hχ ⟨_, C.map_center a b⟩
  constructor
  · ext a
    change H.datum.toLinearMap (φ χ).1 a.val = 0
    simpa only [map_zero, add_zero] using hz a 0
  · ext b
    change (φ χ).2 b = 0
    simpa only [Submodule.coe_zero, map_zero, zero_add] using hz 0 b

/-- Evaluation of a restricted character against a cover cocharacter. -/
def CoverCharacters (L A : BasedDatum.{0,0,0}) (m : A.Y →+ L.Y)
    (e : A.X ≃+ Module.Dual ℤ (corootLattice L)) : Prop :=
  ∀ χ y, A.datum.toLinearMap (coverRestriction L A e χ) y = L.datum.toLinearMap χ (m y)

/-- All three character maps are taken from the same cocharacter diagram. -/
def DiagramProjectionStatement : Prop :=
  ∀ {D L E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D L E A B}
    {P : DiagramRootTable T} (C : DiagramAmbient P H G) (ψ : Isogeny A B),
    IsDiagramIsogeny P ψ →
    ∃ (e₁ : A.X ≃+ Module.Dual ℤ (corootLattice L))
      (e₂ : B.X ≃+ Module.Dual ℤ (corootLattice H)),
      CoverCharacters L A T.e₁ e₁ ∧
      CoverCharacters H B (C.h.symm.toLinearMap.toAddMonoidHom.comp T.e₂) e₂ ∧
      ∀ φ, IsDiagramTranspose C φ → ProjectionSquare G ψ e₁ e₂ φ

end Langlands.Endoscopy.Weighted
