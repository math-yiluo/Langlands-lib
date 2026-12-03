import Langlands.AlgebraicGeometry.ProjectiveSpace.FlatStructure
import Langlands.AlgebraicGeometry.ProjectiveSpace.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! # Polynomial projective space is smooth and geometrically connected -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

namespace Langlands.AlgebraicGeometry.ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

section Smooth

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- Removing one index from `Fin (n + 1)` leaves `n` indices. -/
lemma natCard_ne (j : Fin (n + 1)) : Nat.card {k : Fin (n + 1) // k ≠ j} = n := by
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

/-- Each standard chart algebra is standard smooth of relative dimension `n` over `R`. -/
instance isStandardSmoothOfRelativeDimension_away (j : Fin (n + 1)) :
    Algebra.IsStandardSmoothOfRelativeDimension n R (Away 𝒜 (MvPolynomial.X j)) := by
  have h := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R {k : Fin (n + 1) // k ≠ j}
  rw [natCard_ne] at h
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := n) (chartEquiv R n j)

/-- Polynomial projective space of dimension `n` is smooth of relative dimension `n` over its
base ring. -/
instance smoothOfRelativeDimension_projectiveSpaceToSpec :
    SmoothOfRelativeDimension n (projectiveSpaceToSpec R n) := by
  show SmoothOfRelativeDimension n (_root_.AlgebraicGeometry.ProjSpace.π R n)
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{u} n)
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension.{u} n)
    (_root_.AlgebraicGeometry.ProjSpace.affineOpenCover R n).openCover fun (j : Fin (n + 1)) => ?_
  have hf : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜 (MvPolynomial.X j))))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{u} n)]
    apply RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso)
    rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    infer_instance
  rw [← _root_.AlgebraicGeometry.ProjSpace.awayι_comp_π R n j] at hf
  exact hf

end Smooth

section Connected

variable (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)

/-- The zero ideal of the polynomial ring over a domain, as a point of projective space: the
generic point. -/
def genericPoint : ProjectiveSpectrum (projectiveSpaceGrading R n) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le := by
    intro h
    have hX : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) R) ∈
        HomogeneousIdeal.irrelevant (projectiveSpaceGrading R n) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      exact DirectSum.decompose_of_mem_ne (projectiveSpaceGrading R n)
        (projectiveSpace_X_mem R n 0) one_ne_zero
    have h0 := h hX
    have h0' : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) R) ∈ (⊥ : Ideal _) := by
      rw [← HomogeneousIdeal.toIdeal_bot (𝒜 := projectiveSpaceGrading R n)]
      exact h0
    exact MvPolynomial.X_ne_zero _ ((Ideal.mem_bot).mp h0')

/-- Polynomial projective space over a domain is irreducible: every point specializes from
the zero ideal. -/
instance irreducibleSpace_projectiveSpace : IrreducibleSpace (ProjectiveSpace R n) := by
  have hcl : closure ({genericPoint R n} : Set (ProjectiveSpectrum (projectiveSpaceGrading R n)))
      = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    rw [← ProjectiveSpectrum.le_iff_mem_closure]
    show (⊥ : HomogeneousIdeal (projectiveSpaceGrading R n)) ≤ y.asHomogeneousIdeal
    exact bot_le
  have hirr : IsIrreducible
      (Set.univ : Set (ProjectiveSpectrum (projectiveSpaceGrading R n))) :=
    hcl ▸ isIrreducible_singleton.closure
  exact (irreducibleSpace_def _).mpr hirr

instance connectedSpace_projectiveSpace : ConnectedSpace (ProjectiveSpace R n) :=
  inferInstance

end Connected

/-- Polynomial projective space over a field is geometrically connected. -/
instance geometricallyConnected_projectiveSpaceToSpec (k : Type u) [Field k] (n : ℕ) :
    GeometricallyConnected (projectiveSpaceToSpec k n) := by
  rw [geometricallyConnected_iff, geometrically_iff_of_commRing]
  intro K _ _ Y fst snd h
  have e : Y ≅ ProjectiveSpace K n :=
    h.isoIsPullback _ _ (baseChangeMap_isPullback k K n)
  exact e.hom.homeomorph.connectedSpace_iff.mpr inferInstance

end Langlands.AlgebraicGeometry.ProjectiveSpace
