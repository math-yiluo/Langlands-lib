import Langlands.Endoscopy.Weighted.DiagramShiftDescentFamily
import Langlands.Endoscopy.Weighted.DiagramDescentFamilyProof
import Langlands.Endoscopy.Weighted.DiagramShiftTransportProof

/-! # Proof of `DiagramShiftDescentFamilyStatement` from the descent family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open TwistedConjugacy
open scoped GeometricLie CategoryTheory.MonObj TensorProduct

universe v i

/-- The descent family along moved shift data follows from the descent family
of the matching locus and the transport of shift data along a rational
isomorphism. -/
theorem diagramShiftDescentFamily_of (h₁ : DiagramDescentFamilyStatement.{v, i})
    (h₂ : DiagramShiftTransportStatement) : DiagramShiftDescentFamilyStatement.{v, i} := by
  intro F K _ _ _ _ _ M D _ _ X Y _ B η₀ h I C t exp V m a l b g p n L J R k x Z₀ u H _ _ q w c d
    Γ A N i hl hr hη hD hh hNI hnorm hIη hIC hC ht hV hexp hexpΓ hinj hk hZ hZV hstab hreg
    hu hrange htr hd hqw hc
  have htransport : ∀ y, IsDiagramTorusTransport g (n.moved (q y)) i (w y) R.inner N (t y) ∧
      ((H y).affinePointsTarget (w y) A).range = N.map (MulAut.conj (t y)).toMonoidHom := by
    intro y
    obtain ⟨R', -, hinner, -, -, -, -, hmove⟩ := h₂ R (q y)
    have hR : R'.inner = R.inner := LinearEquiv.ext hinner
    -- The shift theorem takes N to be the geometric image of u.
    rw [← hrange] at htr hd
    have hy := hmove i u (w y) (c y) (hqw y) htr (t y) (d y) (hd y) (hc y)
    rw [hR, hrange] at hy
    exact hy
  have hw : ∀ y, IsClosedSubgroup (w y) := by
    intro y
    have he : w y = (q y).inv ≫ (u ≫ (c y).hom) := (Iso.eq_inv_comp _).mpr (hqw y)
    rw [he]
    exact IsClosedSubgroup.iso_comp (q y).symm (hu.comp_iso (c y))
  refine ⟨fun y => (htransport y).1, fun y => (htransport y).2, ?_⟩
  -- The second conjunct allows us to prescribe the cocharacter map at every twist.
  intro S
  exact (h₁ B η₀ h I C t exp V g k x Z₀ (fun y => n.moved (q y)) w hl hr hη hD hh hNI hnorm
    hIη hIC hC ht hV hexp hexpΓ hinj hk hZ hZV hstab hreg hw (fun y => (htransport y).2)).2
    (fun _ => R.inner) (fun y => (htransport y).1) S

/-- The descent family of the matching locus along moved shift data. -/
theorem diagramShiftDescentFamily : DiagramShiftDescentFamilyStatement.{v, i} :=
  diagramShiftDescentFamily_of diagramDescentFamily diagramShiftTransport

end Langlands.Endoscopy.Weighted
