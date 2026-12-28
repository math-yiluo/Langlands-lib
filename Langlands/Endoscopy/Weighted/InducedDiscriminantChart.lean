import Langlands.Endoscopy.Weighted.DiagonalOrders
import Langlands.Endoscopy.Weighted.InducedPlaceWeight

/-! # Discriminants of induced systems in common generator coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InducedDatum
open Nonstandard Ngo InvariantCoordinates MvPolynomial CentralProjection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : Node S} (A : InducedDatum ρ R) (E : RootInduction ρ σ S M)

/-- Identification of the common Levi roots in an induced system. -/
def commonIndex : A.T ≃ S :=
  Equiv.ofBijective (fun i => ⟨(A.index i.val).val, (A.roots i.val).mp i.property⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (A.index.injective (Subtype.ext (congrArg (fun x : S => x.val) h)))
    · intro i
      obtain ⟨j, hj⟩ := A.index.surjective ⟨i.val, R.property i.property⟩
      exact ⟨⟨j, (A.roots j).mpr (by rw [hj]; exact i.property)⟩,
        Subtype.ext (congrArg (fun x : R.val => x.val) hj)⟩)

theorem index_common (i : S) : (A.index (A.commonIndex.symm i).val).val = i.val :=
  congrArg Subtype.val (A.commonIndex.apply_symm_apply i)

/-- The endoscopic quotient now viewed from the induced ambient system. -/
def commonChart : LeviQuotientChart A.H A.T E.endoscopicDatum where
  weight := A.restrict.e
  index := A.commonIndex.symm
  root i := by rw [A.root, A.index_common]; rfl
  pairing i χ := by rw [A.pairing, A.index_common]; rfl

theorem commonChart_matches : (A.commonChart E).MatchesAction A.η E.endoscopicAction :=
  fun g => ⟨1, fun χ => (A.action g χ).symm⟩

variable (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]

theorem commonChart_point (Y : ToralPoint D K) :
    (A.commonChart E).point k (Y.comp A.restrict.e.toLinearMap) = E.endoscopicChart.point k Y := by
  suffices h : (A.commonChart E).lift k (Y.comp A.restrict.e.toLinearMap) =
      E.endoscopicChart.lift k Y by rw [LeviQuotientChart.point, h]; rfl
  apply toralAlgHom_ext
  intro χ
  obtain ⟨x, rfl⟩ := (A.commonChart E).weight.surjective χ
  rw [LeviQuotientChart.lift_linear]
  exact (E.endoscopicChart.lift_linear k Y (A.restrict.e x)).symm

variable {k} (T : ToralGenerators k E.endoscopicDatum)

theorem aeval_common {Y : ToralPoint D K} {v : Fin (Module.finrank ℤ D.X) → K}
    (hv : E.endoscopicChart.point k Y = point T v) :
    aeval v ((A.commonChart E).ambientDiscriminant T) =
      ToralPoint.rootProduct (D := A.H) (Y.comp A.restrict.e.toLinearMap) := by
  let _ := Fintype.ofFinite A.H.I
  have h := (A.commonChart E).aeval_ambientDiscriminant T (Y.comp A.restrict.e.toLinearMap)
  simp only [A.commonChart_point, hv, point_generator] at h
  exact h

private theorem invariant_dvd {f g : toralInvariants k E.endoscopicDatum} (h : f.val ∣ g.val) :
    f ∣ g := by
  by_cases hf : f.val = 0
  · have hg : g = 0 := Subtype.ext (zero_dvd_iff.mp (hf ▸ h))
    rw [hg]; exact dvd_zero _
  obtain ⟨z, hz⟩ := h
  have hi (w) : toralAction k E.endoscopicDatum w z = z := by
    have he : toralAction k E.endoscopicDatum w g.val = g.val := g.property w
    rw [hz, map_mul, f.property w] at he
    exact mul_left_cancel₀ hf he
  exact ⟨⟨z, hi⟩, Subtype.ext hz⟩

/-- In common quotient coordinates the induced discriminant divides the ambient one. -/
theorem commonChart_dvd : (A.commonChart E).ambientDiscriminant T ∣
    E.endoscopicChart.ambientDiscriminant T := by
  classical
  let _ := Fintype.ofFinite A.H.I
  let _ := Fintype.ofFinite D.I
  apply map_dvd T.equiv.symm
  apply invariant_dvd E
  rw [LeviQuotientChart.restrictInvariant_val, LeviQuotientChart.restrictInvariant_val,
    rootDiscriminant_val, rootDiscriminant_val, map_prod, map_prod]
  simp only [LeviQuotientChart.functions_linear]
  let j : A.H.I → D.I := fun i => (A.index i).val
  let f : D.I → toralAlgebra k D.X := fun i => toralLinear k (D.datum.root i)
  have hj : Function.Injective j := Subtype.val_injective.comp A.index.injective
  have he (i : A.H.I) : toralLinear k ((A.commonChart E).weight (A.H.datum.root i)) = f (j i) :=
    congrArg (toralLinear k) (A.root i)
  simp only [he]
  change (∏ i, f (j i)) ∣ ∏ i, f i
  rw [← Finset.prod_image hj.injOn]
  exact Finset.prod_dvd_prod_of_subset _ _ f (Finset.subset_univ _)

end Langlands.Endoscopy.Weighted.InducedDatum
