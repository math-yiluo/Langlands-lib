import Langlands.Endoscopy.Weighted.DiagramMatchingClasses
import Langlands.Endoscopy.Weighted.DiagramMatchingParameterProof
import Langlands.Endoscopy.Weighted.DiagramMatchingRowProof
import Langlands.Endoscopy.Weighted.HyperspecialMatchingProof
import Langlands.Endoscopy.Weighted.RegularNormalizationProof

/-! # Proof of the rational matching classes of a compact regular argument -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

universe a b d e m v

open scoped CategoryTheory.MonObj
attribute [local instance] diagramTopology affineGroup

/-- Drop the existence of a numbering from the last conclusion once a
surviving twist is known. -/
private theorem and_of_nonempty {A B C D N E G : Prop} (h : A ∧ B ∧ C ∧ D ∧ (N → E ∧ G))
    (hn : N) : A ∧ B ∧ C ∧ D ∧ G :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (h.2.2.2.2 hn).2⟩

set_option maxHeartbeats 800000 in
/-- The matching classes follow from the matching parameter at the argument
and the rational coordinates of the row, through the parametrization on the
hyperspecial coset. -/
theorem diagramMatchingClasses_of (hp : DiagramMatchingParameterStatement.{v})
    (hrow : DiagramMatchingRowStatement.{a,b,d,e,m,v}) :
    DiagramMatchingClassesStatement.{a,b,d,e,m,v} := by
  intro F _ _ _ _ _ D Z X K 𝕂 B O P H _ _ _ _ R C M j hbound hpos hrm gamma hrat hloc J Q
    s c h b g p n L V W U I S A r hpin hdir htor hqs hreg hcomm
  -- The Galois laws at the origin and the matching parameter at `gamma`.
  obtain ⟨hl, hr, -, -, hgamma⟩ := hp O
  obtain ⟨horig, -, ⟨J'⟩⟩ := hgamma gamma J A r hbound hpin hdir htor hrat hqs hreg hcomm
  -- Move the target of the row to `gamma` and realize the row there.
  obtain ⟨C', M', hC't, hrm', hreal⟩ := diagram_row_change_target C M j hrm gamma hrat hloc
  have hrow' := @hrow F _ _ _ _ _ D Z X B O P H _ _ _ _ R C' M' j hbound hpos hrm'
  rw [hC't] at hrow'
  obtain ⟨ℓ, hℓ⟩ := hrow' J'
  refine ⟨J', ℓ, hreal ℓ J'.E J'.Z₀ hℓ, ?_⟩
  let _ := O.galois
  let T := Q.point.twist
  have hne : T.base ∈ T.unit := Q.point.unit
  refine ⟨exists_integral_twist_representatives (SeparableClosure F ≃ₐ[F] SeparableClosure F)
      B ⊤ T.I T.base T.unit,
    fun k => (componentIndex P.A P.R _ P.M P.split ((P.sums j).connected k)
      (P.abelian j k) (P.contains j k) P.levi.ge).1, fun {Y} t ht => ?_⟩
  -- The parametrization on the hyperspecial coset for these representatives.
  obtain ⟨hfin, hnon, -, hSex, hall⟩ := hyperspecialMatching P j D.G D.redG D.M D.redM hbound ℓ t
    J'.E.exp J'.E.domain J'.Z₀ hl hr horig ht J'.E.stable J'.E.conjugate J'.E.galois
    J'.E.injective J'.domain J'.neutral J'.stable J'.centralizer J'.torus.2.2 hℓ.locus
    hℓ.connected R.i R.x hpos hℓ.torsion hℓ.unipotent
  have hgood := hnon hne
  obtain ⟨S, hS⟩ := hSex
  exact ⟨hfin, hgood, ((hall S hS).2.2.2.2 hgood).1, ⟨S, hS⟩,
    fun S' hS' => and_of_nonempty (hall S' hS') hgood⟩

/-- Rational matching classes of a compact regular argument and their multiplicities. -/
theorem diagramMatchingClasses : DiagramMatchingClassesStatement.{a,b,d,e,m,v} :=
  diagramMatchingClasses_of diagramMatchingParameter diagramMatchingRow

end Langlands.Endoscopy.Weighted
