import Langlands.Endoscopy.Weighted.DiagramDescentFamily
import Langlands.Endoscopy.Weighted.DiagramTorusConjugacyProof
import Langlands.Endoscopy.Weighted.DiagramDescentTransportProof
import Langlands.Endoscopy.Weighted.DescentStableClassProof
import Langlands.GroupScheme.AlgebraicGaloisPointDescent

/-! # Proof of `DiagramDescentFamilyStatement` from its diagram inputs -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open TwistedConjugacy
open scoped GeometricLie CategoryTheory.MonObj TensorProduct

universe v i

/-- Over an algebraic closure of a field of characteristic zero, the rational
points of an affine group scheme are the Galois-fixed geometric points. -/
theorem range_extend_eq_fixedGroup {F K : Type} [Field F] [CharZero F] [Field K]
    [Algebra F K] [IsAlgClosure F K] (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine M.X.left] :
    (GaloisPoint.extend F K M).range =
      fixedGroup (K ≃ₐ[F] K) (M.affinePoints (CommAlgCat.of F K)) := by
  have : IsGalois F K := IsAlgClosure.isGalois F K
  ext a
  exact GaloisPoint.mem_range_extend_iff_algebraic F K M a

/-- The assembly follows from the torus conjugacy of centralizer diagrams and
the transport of a diagram's toral class into the Levi. -/
theorem diagramDescentFamily_of (h₁ : DiagramTorusConjugacyStatement)
    (h₂ : DiagramDescentTransportStatement) : DiagramDescentFamilyStatement.{v, i} := by
  intro F K _ _ _ _ _ M D _ _ X Y _ B η₀ h I C t exp V g k x Z₀ n f Γ A N i
    hl hr hη hD hh hNI hnorm hIη hIC hC ht hV hexp hexpΓ hinj hk hZ hZV hstab hreg hf hrange
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  -- The choices made here only witness the first conjunct.
  have hT : ∀ y, ∃ e : g.datum.Y ≃ₗ[ℤ] (n y).datum.Y,
      IsDiagramTorusTransport g (n y) i (f y) e N (t y) :=
    fun y => (h₁ g (n y) h (f y) hD hh (hf y) (t y) (hrange y)).2 k hk
  refine ⟨⟨fun y => (hT y).choose, fun y => (hT y).choose_spec⟩, ?_⟩
  intro e he S W hS hcov huniq
  have hDT := fun y => h₂ g i x Z₀ (n y) (f y) (e y) N (t y) (S y) hZ (he y) (hf y)
    (hrange y) (hS y) (hcov y) (huniq y)
  -- Inclusion, coverage and separation for the images of the given representatives.
  have hrep := fun y => (hDT y).2.2.2
  have hj := range_extend_eq_fixedGroup (K := K) M
  obtain ⟨hloc, hfam, hcent, hmem, hconj⟩ :=
    descentStableClassStatement_holds B (GaloisPoint.extend F K M) ⊤ I N C η₀ t exp V Z₀
      (fun y => leviLieTransport K (f y) '' S y) hj hl hr hη
      (fun _ _ _ => Subgroup.mem_top _) hNI le_top hnorm hIη hIC hC ht
      (fun σ a Z => smul_distrib_smul σ a Z) hV hexp hexpΓ hinj hZV hstab
      (inf_le_left.trans hreg) (fun y => (hrep y).1) (fun y => (hrep y).2.1)
      (fun y => (hrep y).2.2)
  have htop : ((⊤ : Subgroup (GeometricLie.Points K M)).comap
      (GaloisPoint.extend F K M)).map (GaloisPoint.extend F K M) =
        (GaloisPoint.extend F K M).range := by
    rw [Subgroup.comap_top, MonoidHom.range_eq_map]
  rw [htop] at hfam hconj
  exact ⟨fun y => (hDT y).1, fun y => (hDT y).2.2.1, hloc, hfam, hcent, hmem, hconj⟩

/-- The descended family of centralizer diagrams, from the Library's proofs of
the torus conjugacy and of the diagram descent transport. -/
theorem diagramDescentFamily : DiagramDescentFamilyStatement.{v, i} :=
  diagramDescentFamily_of diagramTorusConjugacy diagramDescentTransport

end Langlands.Endoscopy.Weighted
