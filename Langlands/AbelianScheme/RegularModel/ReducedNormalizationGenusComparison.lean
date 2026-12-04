import Langlands.AbelianScheme.RegularModel.FiniteBirationalGenus
import Langlands.AlgebraicGeometry.ProperConnectedAffineConstancy
import WeilConjectures.AlgebraicGeometry.Reduced.ReducedAlgebraicNormalizationFieldChange
import WeilConjectures.AlgebraicGeometry.Regular
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # The genus comparison for componentwise normalization -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Langlands.AbelianScheme

private theorem finrankΓ_eq_one_of_proper_connected_reduced
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} [ConnectedSpace Y] [IsReduced Y]
    (p : Y ⟶ Spec (.of k)) [IsProper p] : p.finrankΓ = 1 := by
  let : IsIso p.appTop := Langlands.AlgebraicGeometry.isIso_appTop_of_proper_connected_reduced k Y p
  let _ := p.ΓAlgebra
  have hb : Function.Bijective (algebraMap (CommRingCat.of k) Γ(Y, ⊤)) := by
    rw [Scheme.Hom.algebraMap_ΓAlgebra]
    exact ConcreteCategory.bijective_of_isIso _
  exact (AlgEquiv.ofBijective (Algebra.ofId (CommRingCat.of k) _) hb).toLinearEquiv.finrank_eq.symm
    |>.trans (Module.finrank_self k)

/-- Componentwise normalization decreases the arithmetic genus of a reduced
proper curve over an algebraically closed field. For an integral curve,
equality implies smoothness. -/
theorem reducedNormalization_genusComparison
    (k : Type u) [Field k] [IsAlgClosed k] {Y : Scheme.{u}} [IsReduced Y]
    (p : Y ⟶ Spec (.of k)) [IsProper p] (hdim : topologicalKrullDim Y ≤ 1) :
    let : Y.Over (Spec (.of k)) := ⟨p⟩
    let : Y.reducedNormalization.Over (Spec (.of k)) := ⟨Y.fromReducedNormalization ≫ p⟩
    Scheme.arithmeticGenus k Y.reducedNormalization ≤ Scheme.arithmeticGenus k Y ∧
      (IsIntegral Y → Scheme.arithmeticGenus k Y.reducedNormalization =
        Scheme.arithmeticGenus k Y → Smooth p) := by
  let N := Y.reducedNormalization
  let n := Y.fromReducedNormalization
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  let : N.Over (Spec (.of k)) := ⟨n ≫ p⟩
  obtain ⟨hfin, hsurj, ⟨U, -, hdense, hU⟩, -⟩ := reduced_algebraic_normalization_field_change Y p
  let : IsFinite n := hfin
  let : Surjective n := hsurj
  let : IsSchemeTheoreticallyDominant n := IsSchemeTheoreticallyDominant.of_isDominant n
  let : IsIso (n ∣_ U) := hU
  obtain ⟨hle, heq⟩ := finiteBirational_genusComparison p n hdim U hdense
  refine ⟨hle, ?_⟩
  intro hY hEq
  let : IsIntegral Y := hY
  let : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (n ≫ p)
  let : IsRegular N := IsRegular.of_isIntegrallyClosed_stalk (normal_normalization Y)
    ((n.topologicalKrullDim_eq_of_surjective).trans_le hdim)
  have hNs : Smooth (n ≫ p) := smooth_of_isRegular _
  have (z : N) : _root_.IsReduced (N.presheaf.stalk z) := by
    let : IsDomain (N.presheaf.stalk z) := (normal_normalization Y z).1
    infer_instance
  let : IsReduced N := isReduced_of_isReduced_stalk _
  let V := n ⁻¹ᵁ U
  let : Nonempty U.toScheme := hdense.nonempty.to_subtype
  let : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  let : IrreducibleSpace V.toScheme := (n ∣_ U).homeomorph.irreducibleSpace_iff.mpr inferInstance
  let : IrreducibleSpace N := by
    have hV : IsIrreducible (V : Set N) :=
      isIrreducible_iff_irreducibleSpace.mpr (inferInstanceAs (IrreducibleSpace V.toScheme))
    exact {
      isPreirreducible_univ := by
        rw [← (dense_preimage_normalization Y p U hdense).closure_eq]
        exact hV.closure.2
      toNonempty := (show Nonempty V.toScheme from inferInstance).map V.ι }
  let : IsIso n := heq
    ((finrankΓ_eq_one_of_proper_connected_reduced p).trans
      (finrankΓ_eq_one_of_proper_connected_reduced (n ≫ p)).symm) hEq
  rw [← IsIso.inv_hom_id_assoc n p]
  infer_instance

end Langlands.AbelianScheme
