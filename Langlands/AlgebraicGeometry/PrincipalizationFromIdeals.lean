import Langlands.AlgebraicGeometry.BlowupSequence
import Langlands.AlgebraicGeometry.NormalCrossingsIdeal
import Langlands.AlgebraicGeometry.Principalization

/-! # Principalization in the form of ideals and in the form of supports -/

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Langlands.AlgebraicGeometry

/-- A consequence of Kollár's Theorem 35 over `ℂ` with empty initial boundary.
On a smooth finite-type scheme, an ideal sheaf with nowhere dense support admits
a finite sequence of blow-ups.
The sequence condition takes smoothness of the centers from clause (1), whose full
condition also requires normal crossings with the preceding total exceptional set
by Definition 25. The final scheme is smooth. Clause (2) gives the local monomial
form of the extended ideal, and clause (3) gives an isomorphism upon restricting
the composite off the original support. -/
def IdealPrincipalizationStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [Smooth Y.hom] [QuasiCompact Y.hom]
    (I : Y.left.IdealSheafData), Dense (I.support.compl : Set Y.left) →
      ∃ (R : Scheme) (S : BlowupSequence Y.left R),
        S.HasSmoothCenters Y.hom ∧ Smooth (S.hom ≫ Y.hom) ∧
        IsStrictNormalCrossingsIdeal (S.hom ≫ Y.hom) (I.comap S.hom) ∧
        IsIso (S.hom ∣_ I.support.compl)

private theorem complement_support_comap {X Y : Scheme} (p : X ⟶ Y)
    (I : Y.IdealSheafData) :
    (I.comap p).support.compl = p ⁻¹ᵁ I.support.compl := by
  apply SetLike.coe_injective
  change ((I.comap p).support : Set X)ᶜ = p ⁻¹' (I.support : Set Y)ᶜ
  rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Set.preimage_compl]

/-- Principalization of ideals gives principalization of supports by applying it to
the vanishing ideal of the closed complement of the dense open. -/
theorem principalization_of_idealPrincipalization (h : IdealPrincipalizationStatement) :
    PrincipalizationStatement := by
  intro Y _ _ V hV
  let I := Scheme.IdealSheafData.vanishingIdeal V.compl
  have hcompl : I.support.compl = V := by
    apply SetLike.coe_injective
    change ((Scheme.IdealSheafData.vanishingIdeal V.compl).support : Set Y.left)ᶜ = (V : Set Y.left)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact compl_compl _
  have hDense : Dense (I.support.compl : Set Y.left) := by
    rw [hcompl]
    exact hV
  obtain ⟨R, S, -, hR, hI, hiso⟩ := h Y I hDense
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  refine ⟨Over.mk (S.hom ≫ Y.hom), hR, Over.homMk S.hom rfl, S.isProper, ?_, ?_⟩
  · change IsIso (S.hom ∣_ V)
    rw [← hcompl]
    exact hiso
  · have hpreimage : (I.comap S.hom).support.compl = S.hom ⁻¹ᵁ V := by
      rw [complement_support_comap, hcompl]
    exact (congrArg (fun U : R.Opens ↦
      IsStrictNormalCrossingsComplement (Over.homMk U.ι rfl :
        Over.mk (U.ι ≫ S.hom ≫ Y.hom) ⟶ Over.mk (S.hom ≫ Y.hom))) hpreimage).mp
      hI.isStrictNormalCrossingsComplement

end Langlands.AlgebraicGeometry
