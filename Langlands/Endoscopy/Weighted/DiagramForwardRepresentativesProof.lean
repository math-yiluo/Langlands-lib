import Langlands.Endoscopy.Weighted.DiagramForwardRepresentatives
import Langlands.Endoscopy.Weighted.DiagramForwardRestrictedClassesProof
import Langlands.Endoscopy.Weighted.DiagramOrbitRefinementProof

/-! # Common representatives and the refinement by the covering group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GroupScheme RationalLie
open scoped _root_.CategoryTheory.MonObj

/-- The ordinary representatives work for both shifted classes. Their
projections, acted on by the inverse transporters, represent precisely
the orbits of the rational covering group. -/
theorem diagramForwardRepresentatives : DiagramForwardRepresentativesStatement := by
  intro F K _ _ _ _ _ _ _ _ m a h b g p n r s L I D E T hqs u v w hreg Zbar hZbar U V W hU
  have h := diagramForwardRestrictedClasses T hqs u v w hreg Zbar hZbar hU
  refine ⟨h, ?_⟩
  obtain ⟨-, hmap, Z, hs, hd, hsq, -, -, hr⟩ := h
  let i := Lie.targetMapLinear T.face.incl F
  let j := Lie.targetMapLinear E.face.incl F
  let f := T.small.shift Z
  let d := D.shift (i Z)
  have hf : Set.BijOn f (E.small.classOf U) V :=
    ((diagramLeviShift T.small u v w hreg Zbar hZbar hU).2.2 Z hs).2.1
  have hd' : Set.BijOn d (I.classOf U) W :=
    ((diagramLeviShift D u v w hreg Zbar hZbar hU).2.2 (i Z) hd).2.1
  obtain ⟨hne, -, -, ρ, pr, hπ, -, he, hl, -, _, hrep⟩ :=
    diagramOrbitRefinement T.small u v w hreg Zbar hZbar Z hs hU
  have hr' : ∀ (J : Type) (X : J → r.lie),
      LieOrbitRepresentatives (rationalPoints s.group) V (fun l => f (X l)) →
      LieOrbitRepresentatives (rationalPoints n.group) W (fun l => d (j (X l))) := by
    rw [← hf.image_eq, ← hd'.image_eq]
    exact hr
  have hl' : ∀ x ∈ V, pr x ∈ E.small.classOf U ∧ f (pr x) = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hf.surjOn hx
    have hp : pr (f y) = y := hl y
    rw [hp]
    exact ⟨hy, rfl⟩
  refine ⟨hne hqs, Z, ρ, pr, hs, hd, hπ, he, ?_, ?_⟩
  · intro x hx
    obtain ⟨hp, hfx⟩ := hl' x hx
    exact ⟨hp, hfx, hmap hp, (hsq (pr x)).symm.trans (congrArg i hfx)⟩
  · intro x hx
    obtain ⟨hfin, hX, hsc, hinj, hcov⟩ := hrep x hx
    refine ⟨hfin, hX, ?_, hsc, hinj, hcov⟩
    let X := lieClassPoint K s.group x
    have hX' : (fun l => f (pr (X l))) = X := funext fun l => (hl' _ (hX.mem l)).2
    have hY : (fun l => d (j (pr (X l)))) = fun l => i (X l) := by
      funext l
      exact (hsq _).symm.trans (congrArg i (congrFun hX' l))
    change LieOrbitRepresentatives (rationalPoints n.group) W (fun l => i (X l))
    rw [← hY]
    exact hr' _ (fun l => pr (X l)) (by rw [hX']; exact hX)

end Langlands.Endoscopy.Weighted
