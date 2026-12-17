import Langlands.AlgebraicGeometry.NormalizationModuli.FlatFamily
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Affine
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # The common open of a bounded map -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Picard Picard.RelativeEffectiveCartierLocus Picard.PicardHilbertPiecesReduction
open Scheme.IdealSheafData

variable {S X Z : Scheme.{u}} {f : X ⟶ S} {ξ : Z ⟶ X} {J I : X.IdealSheafData}

/-- The open where the denominator ideal is the unit ideal. -/
def denominatorOpen (J : X.IdealSheafData) : X.Opens :=
  ⟨(J.support : Set X)ᶜ, J.support.isClosed.isOpen_compl⟩

/-- A Cartier equation avoids all the minimal primes, including on nonreduced schemes. -/
theorem notMem_support_of_generic (h : IsEffectiveCartierIdeal J) {x : X}
    (hx : x ∈ genericPoints X) : x ∉ J.support := by
  obtain ⟨U, hxU, d, hd, hr⟩ := hasLocalEquation_of_isEffectiveCartierIdeal h x
  let p := U.2.primeIdealOf ⟨x, hxU⟩
  have hp : p.asIdeal ∈ minimalPrimes Γ(X, U.1) := by
    rw [← genericPointsInOpenEquivMinimalPrimes_asIdeal U.2 ⟨⟨x, hx⟩, hxU⟩]
    exact Subtype.property _
  intro hs
  have hmem : p ∈ U.2.fromSpec ⁻¹' X.zeroLocus (U := U.1) (J.ideal U : Set Γ(X, U.1)) := by
    change U.2.fromSpec (U.2.primeIdealOf ⟨x, hxU⟩) ∈ X.zeroLocus (U := U.1) (J.ideal U : Set Γ(X, U.1))
    exact (congrArg (fun y : X => y ∈ X.zeroLocus (U := U.1) (J.ideal U : Set Γ(X, U.1)))
      (U.2.fromSpec_primeIdealOf ⟨x, hxU⟩)).mpr ((mem_support_iff_of_mem (U := U) hxU).mp hs)
  rw [U.2.fromSpec_preimage_zeroLocus] at hmem
  have hd' : d ∈ p.asIdeal := hmem (by rw [hd]; exact Ideal.mem_span_singleton_self d)
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hd' hp
    (isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp hr))

/-- A relative divisor has fibrewise dense complement. -/
theorem dense_compl_fiber (h : IsRelativeEffectiveCartierIdeal f J) (s : S) :
    Dense (f.fiberι s ⁻¹' (denominatorOpen J : Set X)) := by
  have he : IsEffectiveCartierIdeal (J.comap (f.fiberι s)) :=
    (bc_comap RelativeEffectiveDivisorBaseChangeProof.relativeEffectiveDivisorBaseChange
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) J h).choose.1
  refine (dense_iff_closure_eq.mpr genericPoints.closure).mono fun z hz => ?_
  have h' := notMem_support_of_generic he hz
  rw [support_comap] at h'
  exact h'

private lemma cartier_top (X : Scheme.{u}) : IsEffectiveCartierIdeal (⊤ : X.IdealSheafData) := by
  apply LocalEquationCartier.isEffectiveCartierIdeal_of_local
  intro x
  obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  exact ⟨⟨U, hu⟩, hx, 1, by simp, by intro a b e; simpa using e⟩

namespace IsBoundedMap

/-- A bounded map is an isomorphism wherever its denominator is the unit ideal. -/
theorem isIso_restrict (h : IsBoundedMap ξ J I) (U : X.Opens) (hu : J.comap U.ι = ⊤) :
    IsIso (ξ ∣_ U) := by
  have hc : IsEffectiveCartierIdeal (J.comap U.ι) := hu.symm ▸ cartier_top _
  obtain ⟨k, hk, -⟩ := (h.existsUnique_lift hc).mpr (by rw [hu]; exact le_top)
  let sq := (isPullback_morphismRestrict ξ U).flip
  have he : k ≫ ξ = 𝟙 _ ≫ U.ι := by rw [hk, Category.id_comp]
  let w := sq.lift k (𝟙 _) he
  have hw : w ≫ (ξ ⁻¹ᵁ U).ι = k := sq.lift_fst _ _ _
  have hw' : w ≫ (ξ ∣_ U) = 𝟙 _ := sq.lift_snd _ _ _
  refine ⟨w, ?_, hw'⟩
  apply (cancel_mono (ξ ⁻¹ᵁ U).ι).mp
  rw [Category.assoc, hw, Category.id_comp]
  have h' : IsEffectiveCartierIdeal (J.comap ((ξ ∣_ U) ≫ U.ι)) := by
    rw [comap_comp, hu, comap_top]
    exact cartier_top _
  exact h.lift_unique h' (by rw [Category.assoc, hk]) sq.w

/-- A bounded map is birational even when the base has nilpotents. -/
theorem birational (h : IsBoundedMap ξ J I) : IsBirational ξ := by
  let U := denominatorOpen J
  refine isBirational_of_isIso_morphismRestrict ξ U (h.isIso_restrict U ?_) ?_
    (fun _ hx => notMem_support_of_generic h.cartier hx)
  · exact (disjoint_support_iff_comap_ι_eq_top J U).mp (Set.disjoint_left.mpr fun _ hv hs => hv hs)
  · intro z hz
    have he := notMem_support_of_generic h.cartier_comap hz
    rw [support_comap] at he
    exact he

/-- Proper bounded maps with smooth source over the base are simultaneous
normalizations when the target is proper and the denominator relative Cartier. -/
theorem simultaneous (h : IsBoundedMap ξ J I) (hJ : IsRelativeEffectiveCartierIdeal f J)
    [IsProper ξ] [IsProper f] [Smooth (ξ ≫ f)] : IsSimultaneousNormalization f ξ := by
  let U := denominatorOpen J
  exact ⟨inferInstance, h.birational, inferInstance, inferInstance, U,
    h.isIso_restrict U ((disjoint_support_iff_comap_ι_eq_top J U).mp (Set.disjoint_left.mpr fun _ hv hs => hv hs)),
    dense_compl_fiber hJ⟩

end IsBoundedMap

end Langlands.AlgebraicGeometry.NormalizationModuli
