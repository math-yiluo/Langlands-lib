import Langlands.Stabilization.Geometric.Descent.RescaleBasis
import Langlands.Stabilization.Geometric.Descent.Induction

/-! # Coefficient recursion under a change of invariant basis normalization -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} (s : D.Γ → ℂˣ)

/-- Keep the auxiliary distributions, labels and test matching fixed. -/
def AuxiliaryTransfer.rescale (E : AuxiliaryTransfer D) (s : D.Γ → ℂˣ) :
    AuxiliaryTransfer (D.rescale s) where
  base := E.base
  quasiSplitBase := E.quasiSplitBase
  H := E.H
  quasiSplit := E.quasiSplit
  extension := E.extension
  smaller := E.smaller
  innerAtEquality := E.innerAtEquality
  center := E.center
  character := E.character
  tests := E.tests
  basis := E.basis
  weight := E.weight
  image := E.image
  Match := E.Match

theorem AuxiliaryTransfer.rescale_matches (E : AuxiliaryTransfer D) :
    (E.rescale s).MatchesBasis ↔ E.MatchesBasis := by
  unfold MatchesBasis
  refine forall_congr' fun f => forall_congr' fun t =>
    imp_congr Iff.rfl (forall_congr' fun d => ?_)
  have he : (E.rescale s).image d = E.image d := rfl
  cases h : E.image d with
  | none =>
    have hn : (E.rescale s).image d = none := he.trans h
    rw [hn]
    exact Iff.rfl
  | some b =>
    have hb : (E.rescale s).image d = some b := he.trans h
    rw [hb]
    exact Iff.rfl

namespace CoefficientFamilies

variable (C : CoefficientFamilies.{u,v,w,r} D)

/-- Take the coordinates of the original invariant distributions in the new bases. -/
def rescale (C : CoefficientFamilies.{u,v,w,r} D) (s : D.Γ → ℂˣ) :
    CoefficientFamilies.{u,v,w,r} (D.rescale s) where
  proper := ⟨C.proper.reps, fun e => (C.proper.aux e).rescale s⟩
  invariant k p := ((D.rescale s).A p).repr ((D.A p).repr.symm (C.invariant k p))
  lower := C.lower
  lowerEll := C.lowerEll
  finite := C.finite

theorem rescale_matches : (C.rescale s).proper.Matches ↔ C.proper.Matches :=
  forall_congr' fun i => and_congr Iff.rfl ((C.proper.aux i).rescale_matches s)

theorem rescale_properSum (k : GeometricRange) (p : ζ.Part S) :
    (C.rescale s).properSum k p = C.properSum k p := rfl

theorem rescale_invariant (k : GeometricRange) (p : ζ.Part S) (i : D.gamma p) :
    (C.rescale s).invariant k p i = ((s ⟨p,i⟩)⁻¹ : ℂˣ).val * C.invariant k p i := by
  change ((D.rescale s).A p).repr ((D.A p).repr.symm (C.invariant k p)) i = _
  rw [D.rescale_repr, LinearEquiv.apply_symm_apply]

theorem rescale_residual (k : GeometricRange) (p : ζ.Part S) :
    (C.rescale s).residualCoordinates k p = C.residualCoordinates k p := by
  unfold residualCoordinates CoefficientFibre.stableCoeff CoefficientFibre.residual
  change ((D.rescale s).B p).repr (((D.rescale s).A p).repr.symm
    (((D.rescale s).A p).repr ((D.A p).repr.symm (C.invariant k p))) - (C.rescale s).properSum k p) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem rescale_endoscopic (k : GeometricRange) (p : ζ.Part S) (i : D.gamma p) :
    (C.rescale s).endoscopicCoordinates k p i =
      ((s ⟨p,i⟩)⁻¹ : ℂˣ).val * C.endoscopicCoordinates k p i := by
  unfold endoscopicCoordinates CoefficientFibre.endoscopicCoeff
  rw [rescale_residual]
  exact D.rescale_repr s p _ i

theorem rescale_aEll (g : D.Γ) :
    (C.rescale s).aEll g = ((s g)⁻¹ : ℂˣ).val * C.aEll g :=
  C.rescale_invariant s .elliptic g.1 g.2

theorem rescale_aEndEll (g : D.Γ) :
    (C.rescale s).aEndEll g = ((s g)⁻¹ : ℂˣ).val * C.aEndEll g :=
  C.rescale_endoscopic s .elliptic g.1 g.2

theorem rescale_bEll (h : G.toMultipleGroup.IsQuasiSplit) (d : D.ΔE) :
    (C.rescale s).bEll h d = C.bEll h d := by
  unfold bEll
  erw [rescale_residual]
  rfl

theorem rescale_eq_iff (g : D.Γ) :
    (C.rescale s).aEndEll g = (C.rescale s).aEll g ↔ C.aEndEll g = C.aEll g := by
  rw [rescale_aEndEll, rescale_aEll]
  exact ⟨mul_left_cancel₀ ((s g)⁻¹).ne_zero, congrArg _⟩

private theorem mul_ne_zero_unit (z : ℂˣ) (a : ℂ) : (z : ℂ) * a ≠ 0 ↔ a ≠ 0 :=
  ⟨fun h ha => h (by rw [ha, mul_zero]), mul_ne_zero z.ne_zero⟩

theorem rescale_inputs : (C.rescale s).EllipticInputs ↔ C.EllipticInputs := by
  unfold EllipticInputs
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun g => ?_
  erw [rescale_invariant, mul_ne_zero_unit]
  exact Iff.rfl

theorem rescale_mem_ΔEell (d : D.ΔE) : d ∈ (C.rescale s).ΔEell ↔ d ∈ C.ΔEell := by
  unfold ΔEell
  simp only [Set.mem_ofPred_eq]
  refine or_congr ?_ Iff.rfl
  refine exists_congr fun g => and_congr Iff.rfl ?_
  erw [D.rescale_inverse, mul_ne_zero_unit]

theorem rescale_mem_Δell (d : D.ΔE) : d ∈ (C.rescale s).Δell ↔ d ∈ C.Δell :=
  and_congr (C.rescale_mem_ΔEell s d) Iff.rfl

theorem rescale_mem_ΓEell (g : D.Γ) : g ∈ (C.rescale s).ΓEell ↔ g ∈ C.ΓEell := by
  unfold ΓEell
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun d => and_congr (C.rescale_mem_ΔEell s d) ?_
  erw [D.rescale_transfer, mul_ne_zero_unit]

theorem rescale_comparison : (C.rescale s).EllipticComparison ↔ C.EllipticComparison := by
  unfold EllipticComparison
  apply and_congr
  · refine forall_congr' fun g => imp_congr (C.rescale_mem_ΓEell s g)
      (imp_congr Iff.rfl (C.rescale_eq_iff s g))
  · refine forall_congr' fun h => forall_congr' fun d => imp_congr (C.rescale_mem_ΔEell s d)
      (imp_congr (D.rescale_admissibleΔE s d)
        (imp_congr (not_congr (C.rescale_mem_Δell s d)) ?_))
    erw [rescale_bEll]

end CoefficientFamilies

namespace Descent

variable (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    {V : GeometricTests χ S} {A : DistributionBasis χ S V}
    (C : CoefficientFamilies.{u,v,w,r} A) (t : A.Γ → ℂˣ)

theorem rescale_centralΔE (d : A.ΔE) :
    CentralΔE q (A.rescale t) d ↔ CentralΔE q A d := by
  unfold CentralΔE
  rw [A.rescale_transfer_support]
  exact Iff.rfl

theorem rescale_noncentral :
    NoncentralComparison q (C.rescale t) ↔ NoncentralComparison q C := by
  unfold NoncentralComparison
  apply and_congr
  · refine forall_congr' fun g => imp_congr (C.rescale_mem_ΓEell t g)
      (imp_congr Iff.rfl (imp_congr Iff.rfl (C.rescale_eq_iff t g)))
  · refine forall_congr' fun h => forall_congr' fun d => imp_congr (C.rescale_mem_ΔEell t d)
      (imp_congr (A.rescale_admissibleΔE t d)
        (imp_congr (not_congr (rescale_centralΔE q t d))
          (imp_congr (not_congr (C.rescale_mem_Δell t d)) ?_)))
    erw [C.rescale_bEll]

theorem rescale_central :
    CentralComparison q (C.rescale t) ↔ CentralComparison q C := by
  unfold CentralComparison
  apply and_congr
  · refine forall_congr' fun g => imp_congr (C.rescale_mem_ΓEell t g)
      (imp_congr Iff.rfl (imp_congr Iff.rfl (C.rescale_eq_iff t g)))
  · refine forall_congr' fun h => forall_congr' fun d => imp_congr (C.rescale_mem_ΔEell t d)
      (imp_congr (A.rescale_admissibleΔE t d)
        (imp_congr (rescale_centralΔE q t d)
          (imp_congr (not_congr (C.rescale_mem_Δell t d)) ?_)))
    erw [C.rescale_bEll]

end Descent
end Langlands.Stabilization.Geometric
