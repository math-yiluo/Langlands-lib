import Langlands.AllFieldBZ.Representation.Classification.TemperedTensorExponents
import Langlands.AllFieldBZ.Representation.Classification.TemperedExponentCriterion
import Langlands.AllFieldBZ.Representation.Geometric.GeometricLemmaProof
import Langlands.AllFieldBZ.Representation.Induction.BlockFactors
import Langlands.AllField.Representation.Exponents.JacquetEigenvectorProof
import Langlands.Representation.Parabolic.LocalFieldRefinedJacquetTensorProof
import Langlands.Representation.Classification.InductionWeakJacquetBoundsAssembly
import Langlands.Representation.Classification.ProductLeviDualOppositeAdapter

/-! # Weak Jacquet bounds for an arbitrary normalized product -/

noncomputable section

namespace Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData

open Langlands.GeneralLinear Langlands.AllFieldBZ.Classification
open Langlands.Geometric hiding GeometricLemmaTheorem PadicGeometricLemmaTheorem geometricPieceFunctor jacquetInductionFunctor
open Langlands.AllFieldBZ.Geometric CategoryTheory

section Modulus
variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData) {n : ℕ}
  (C : BlockShape n) (R : BlockRefinement C)

/-- The inner blocks of a block scalar of `C` are constant block scalars. -/
theorem refinedLeviBlock_refinedBlockScalar (a : Fin C.length → F.Carrierˣ) (i : Fin C.length) :
    refinedLeviBlock C R i (refinedBlockScalar C R a) =
      (R i).blockScalarLevi F.Carrier fun _ => a i := by
  rw [refinedLeviBlock, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq]
  apply Subtype.ext
  exact (leviEmbedding_blockScalarLevi_const (R i) (a i)).symm

/-- The explicit refined modulus is trivial on the block scalars of `C`. -/
theorem refinedLeviModulus_refinedBlockScalar (a : Fin C.length → F.Carrierˣ) :
    T.refinedLeviModulus C R (refinedBlockScalar C R a) = 1 := by
  rw [refinedLeviModulus_apply]
  apply Finset.prod_eq_one
  intro i _
  rw [refinedLeviBlock_refinedBlockScalar]
  exact T.leviModulus_scalar (R i) (a i)

/-- The positive half modulus is trivial on the block scalars of `C`. -/
theorem refinedLeviHalfModulus_refinedBlockScalar (a : Fin C.length → F.Carrierˣ) :
    T.refinedLeviHalfModulus C R (refinedBlockScalar C R a) = 1 := by
  have h : refinedBlockScalar C R a ∈ (T.refinedLeviHalfModulus C R).ker := by
    rw [refinedLeviHalfModulus_ker]
    exact T.refinedLeviModulus_refinedBlockScalar C R a
  exact h
end Modulus

variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData)
variable {n : ℕ} (B C : BlockShape n) (w : Equiv.Perm (Fin n))
  (S : BlockRefinement B) (R : BlockRefinement C)
  (hS : sourceLevi F.Carrier B C w = refinedLevi F.Carrier B S)
  (hR : sourceLevi F.Carrier C B w⁻¹ = refinedLevi F.Carrier C R)

/-- A generalized eigencharacter of the block scalars of `C` on one geometric
piece is the chamber restriction of a generalized eigencharacter of the
flattened block scalars on the refined Jacquet module. -/
theorem isGeneralizedEigencharacter_of_geometricPiece :
    letI := T.topology
    ∀ (σ' : SmoothRep.{0, 0, 0} ℂ (B.Levi F.Carrier))
      (χ : (Fin C.length → F.Carrierˣ) →* ℂˣ),
      IsGeneralizedEigencharacter
        (((geometricPieceFunctor T B C w S R hS hR).obj σ').ρ.comp
          (C.blockScalarLevi F.Carrier)) χ →
      IsGeneralizedEigencharacter
        (((T.normalizedRefinedJacquet B S σ'.representation).comp
          (flattenedBlockScalar B S F.Carrier)).comp
            (chamberRestriction B C w S F.Carrier)) χ := by
  let := T.topology
  intro σ' χ h1
  have h2 := isGeneralizedEigencharacter_of_normalizedRefinedInductionFunctorOf C R
    (T.refinedLeviHalfModulus C R) (T.refinedLeviHalfModulus_refinedBlockScalar C R) _ χ h1
  have h3 := (isGeneralizedEigencharacter_subgroupEqualityFunctor _ _ hR _
    (refinedBlockScalar C R) χ).mp h2
  have h4 : IsGeneralizedEigencharacter
      (((subgroupEqualityFunctor _ _ hS.symm).obj
          ((T.normalizedRefinedJacquetFunctor B S).obj σ')).representation.comp
        ((intersectionLeviConjugation F.Carrier B C w).symm.toMonoidHom.comp
        ((MulEquiv.subgroupCongr hR).symm.toMonoidHom.comp (refinedBlockScalar C R)))) χ :=
    h3
  have h5 := (isGeneralizedEigencharacter_subgroupEqualityFunctor _ _ hS.symm _ _ χ).mp h4
  have hcomp : (MulEquiv.subgroupCongr hS.symm).symm.toMonoidHom.comp
      ((intersectionLeviConjugation F.Carrier B C w).symm.toMonoidHom.comp
        ((MulEquiv.subgroupCongr hR).symm.toMonoidHom.comp (refinedBlockScalar C R))) =
      (flattenedBlockScalar B S F.Carrier).comp (chamberRestriction B C w S F.Carrier) := by
    refine MonoidHom.ext fun b => Subtype.ext ?_
    exact intersectionLeviConjugation_symm_blockScalar B C w S F.Carrier hS b _ rfl
  rw [hcomp] at h5
  exact h5


variable {V : Fin B.length → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i))

include hS in
/-- The chamber restriction is bounded because each inner Jacquet exponent
is evaluated in its own closed contracting chamber. -/
theorem norm_le_one_of_productPiece
    (hw : ∀ i, StrictMono (fun a : Fin (B.size i) => w (B.index i a))) :
    letI := T.topology
    (∀ i, IsAdmissible (σ i)) → (∀ i, WeakJacquetBounds T (σ i)) →
    ∀ (χ : (Fin C.length → F.Carrierˣ) →* ℂˣ),
      IsGeneralizedEigencharacter
        (((T.normalizedRefinedJacquet B S (B.blockTensor σ)).comp
          (flattenedBlockScalar B S F.Carrier)).comp (chamberRestriction B C w S F.Carrier)) χ →
      ∀ a : Fin C.length → F.Carrierˣ,
        Monotone (fun i => T.normalizedAbs (a i : F.Carrier)) →
        ‖(χ a : ℂ)‖ ≤ 1 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro hadm hprem χ hχ a ha
  let π := fun i => T.normalizedJacquet (S i) (σ i)
  have hπ : ∀ i, IsAdmissible (π i) := by
    intro i
    change IsAdmissible (LocalFieldData.normalizedJacquet T (S i) (σ i))
    rw [← AllField.Parabolic.twist_inverseHalfCharacter_leviCoinvariants]
    exact AllField.Parabolic.normalizedJacquetAdmissibility F.Carrier T (S i) (V i) (σ i) (hadm i)
  let A := fun i => Fin (S i).length → F.Carrierˣ
  let φ : ∀ i, A i →* (S i).Levi F.Carrier := fun i => (S i).blockScalarLevi F.Carrier
  let β : (Fin C.length → F.Carrierˣ) →* ∀ i, A i :=
    MonoidHom.pi fun i => MonoidHom.pi fun j =>
      (Pi.evalMonoidHom (fun _ => F.Carrierˣ) (B.flattenBlockEquiv S ⟨i, j⟩)).comp
        (chamberRestriction B C w S F.Carrier)
  have hc : ∀ i, Continuous (φ i) := fun i => continuous_pi fun j =>
    (GeneralLinear.scalarContinuous (n := (S i).size j)).continuous.comp (continuous_apply j)
  refine norm_le_one_of_external_exponent π hπ φ hc
    (fun i => (S i).blockScalarLevi_commute F.Carrier) β χ ?_ a ?_
  · let γ := (flattenedBlockScalar B S F.Carrier).comp (chamberRestriction B C w S F.Carrier)
    let Φ := MonoidHom.pi fun i => (φ i).comp (Pi.evalMonoidHom A i)
    have heq : Φ.comp β = (refinedLeviEquiv F.Carrier B S).symm.toMonoidHom.comp γ := by
      refine MonoidHom.ext fun b => funext fun i => ?_
      simp only [MonoidHom.comp_apply, γ, flattenedBlockScalar_apply,
        flattenedLeviEquiv, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        MulEquiv.symm_apply_apply, flattenedLeviProductEquiv_blockScalarLevi]
      rfl
    change IsGeneralizedEigencharacter ((FiniteTensor.external π).comp (Φ.comp β)) χ
    rw [heq]
    obtain ⟨⟨e, _⟩⟩ := RefinedJacquetTensor.localFieldRefinedJacquetTensor F.Carrier T n B S
      (fun i => Rep.of (σ i))
    let f : Representation.IntertwiningMap
        ((T.normalizedRefinedJacquet B S (B.blockTensor σ)).comp γ)
        ((FiniteTensor.external π).comp ((refinedLeviEquiv F.Carrier B S).symm.toMonoidHom.comp γ)) :=
      { toLinearMap := e.toLinearEquiv.toLinearMap
        isIntertwining' := fun b => e.isIntertwining' (γ b) }
    obtain ⟨k, hk⟩ := hχ
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hk
    refine isGeneralizedEigencharacter_of_map_ne_zero f χ k hv ?_
    exact fun h => hv0 (e.injective (h.trans (map_zero e).symm))
  · intro j ψ hop he
    exact hprem j (S j) ψ hop he (β a j) (ha.comp (monotone_chamberIndex B C w S hS hw j))

/-- Normalized products preserve weak Jacquet bounds. -/
theorem weakJacquetBounds_normalizedProduct (hn : 0 < n) :
    letI := T.topology
    (∀ i, IsAdmissible (σ i)) → (∀ i, WeakJacquetBounds T (σ i)) →
    WeakJacquetBounds T (T.normalizedProductInduced B σ) := by
  let := T.topology
  intro hadm hprem C χ _ hχ a ha
  have hgeo := padicGeometricLemma.{0, 0} F T n hn B C
  obtain ⟨S, R, hS, hR, m, e, hglued⟩ := hgeo
  obtain ⟨perm, s, hs⟩ := hglued
  let X : SmoothRep.{0, 0, 0} ℂ (B.Levi F.Carrier) := SmoothRep.of (B.blockTensor σ) (FiniteTensor.isAdmissible_external σ hadm).1
  have h0 : IsGeneralizedEigencharacter
      (((jacquetInductionFunctor.{0, 0} T B C).obj X).ρ.comp
        (C.blockScalarLevi F.Carrier)) χ :=
    hχ
  obtain ⟨i, hi⟩ := s.exists_graded_isGeneralizedEigencharacter X
    (C.blockScalarLevi F.Carrier) χ h0
  obtain ⟨w, hw⟩ : ∃ w, w = e (perm i) := ⟨_, rfl⟩
  have iso : Nonempty (s.graded i ≅
      geometricPieceFunctor T B C w.val (S w) (R w) (hS w).2.1 (hR w).2.1) := by
    subst hw
    have h := hs i
    simp only [Function.comp_apply] at h
    exact h
  have h1 : IsGeneralizedEigencharacter
      (((geometricPieceFunctor T B C w.val (S w) (R w) (hS w).2.1 (hR w).2.1).obj X).ρ.comp
        (C.blockScalarLevi F.Carrier)) χ :=
    isGeneralizedEigencharacter_comp_of_iso (iso.some.app X) _ χ hi
  have h6 := T.isGeneralizedEigencharacter_of_geometricPiece B C w.val (S w) (R w)
    (hS w).2.1 (hR w).2.1 X χ h1
  exact T.norm_le_one_of_productPiece B C w.val (S w) (hS w).2.1 σ w.2.1 hadm hprem χ h6 a ha

end Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData
