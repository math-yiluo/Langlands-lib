import Langlands.Cohomology.RightDerivedSequence
import Langlands.Cohomology.TopologicalDerivedSections
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.OrderIsoNat

/-! # The cohomology stabilization in Serre's hyperplane argument -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter
open Langlands.Cohomology.TopologicalDerivedSections

universe u

namespace Langlands.Cohomology.ArtinComparison

/-- In a sequence of vector-space sheaves, assume the first cohomology of every term is
finite-dimensional, and the second cohomology of the kernels and first cohomology of the
cokernels of the transition maps eventually vanish. Then the maps on global sections of the
next term onto global sections of the cokernel are eventually surjective. -/
def ProjectiveHyperplaneCohomologyStabilizationStatement : Prop :=
  ∀ (X : TopCat.{u}) (K : Type u) [Field K]
    (F : ℕ → ModuleSheaf X K) (f : ∀ m : ℕ, F m ⟶ F (m + 1)),
    (∀ m, Module.Finite K ((ordinaryCohomology X K 1).obj (F m) : Type u)) →
    (∀ᶠ m in atTop, IsZero ((ordinaryCohomology X K 2).obj (kernel (f m)))) →
    (∀ᶠ m in atTop, IsZero ((ordinaryCohomology X K 1).obj (cokernel (f m)))) →
    ∀ᶠ m in atTop,
      Epi ((Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := K)).map
        (cokernel.π (f m)))

theorem projectiveHyperplaneCohomologyStabilization :
    ProjectiveHyperplaneCohomologyStabilizationStatement.{u} := by
  intro X K _ F f finite hKernel hCokernel
  let := HasDerivedCategory.standard (ModuleSheaf X K)
  let := HasDerivedCategory.standard (ModuleCat.{u} K)
  let sections := Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := K)
  let H := sections.rightDerived
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hKernel.and hCokernel)
  let quotientSequence (m : ℕ) :=
    ShortComplex.mk (Abelian.image.ι (f m)) (cokernel.π (f m)) (kernel.condition _)
  have quotientExact (m : ℕ) : (quotientSequence m).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π (f m)))
      inferInstance inferInstance
  have epiToImage (m : ℕ) (hm : N ≤ m) : Epi ((H 1).map (Abelian.factorThruImage (f m))) := by
    let S := ShortComplex.mk (kernel.ι (f m)) (Abelian.factorThruImage (f m)) (by
      simp [← cancel_mono (Abelian.image.ι (f m))])
    let T := ShortComplex.mk (kernel.ι (f m)) (f m) (kernel.condition _)
    let φ : S ⟶ T :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := Abelian.image.ι (f m)
        comm₁₂ := by simp [S, T]
        comm₂₃ := by simp [S, T] }
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (ShortComplex.exact_kernel _))
      inferInstance inferInstance
    exact (DerivedPlus.rightDerived_exact₃ sections hS 1 2 rfl).epi_f
      ((hN m hm).1.eq_of_tgt _ _)
  have epiFromImage (m : ℕ) (hm : N ≤ m) : Epi ((H 1).map (Abelian.image.ι (f m))) :=
    (DerivedPlus.rightDerived_exact₂ sections (quotientExact m) 1).epi_f
      ((hN m hm).2.eq_of_tgt _ _)
  have finiteImage (m : ℕ) (hm : N ≤ m) :
      Module.Finite K ((H 1).obj (Abelian.image (f m)) : Type u) := by
    have : Module.Finite K ((H 1).obj (F m) : Type u) := finite m
    exact Module.Finite.of_surjective ((H 1).map (Abelian.factorThruImage (f m))).hom
      ((ModuleCat.epi_iff_surjective _).1 (epiToImage m hm))
  let dim (m : ℕ) := Module.finrank K ((H 1).obj (F m) : Type u)
  have dimensionBounds (m : ℕ) (hm : N ≤ m) :
      let d := Module.finrank K ((H 1).obj (Abelian.image (f m)) : Type u)
      dim (m + 1) ≤ d ∧ d ≤ dim m := by
    have : Module.Finite K ((H 1).obj (F m) : Type u) := finite m
    have : Module.Finite K ((H 1).obj (Abelian.image (f m)) : Type u) := finiteImage m hm
    have h₁ := (ModuleCat.epi_iff_surjective _).1 (epiToImage m hm)
    have h₂ := (ModuleCat.epi_iff_surjective _).1 (epiFromImage m hm)
    exact ⟨LinearMap.finrank_le_finrank_of_surjective h₂,
      LinearMap.finrank_le_finrank_of_surjective h₁⟩
  have antitoneTail : Antitone (fun m => dim (N + m)) :=
    antitone_nat_of_succ_le fun m =>
      (dimensionBounds (N + m) (Nat.le_add_right N m)).1.trans
        (dimensionBounds (N + m) (Nat.le_add_right N m)).2
  obtain ⟨r, hr⟩ := WellFoundedLT.antitone_chain_condition antitoneTail
  refine eventually_atTop.2 ⟨N + r, fun m hm => ?_⟩
  have hmN : N ≤ m := (Nat.le_add_right N r).trans hm
  have constant : ∀ j, N + r ≤ j → dim (N + r) = dim j := by
    intro j hj
    have hNj : N ≤ j := (Nat.le_add_right N r).trans hj
    simpa [Nat.add_sub_of_le hNj] using hr (j - N) (by omega)
  have sameDim : dim m = dim (m + 1) :=
    (constant m hm).symm.trans (constant (m + 1) (hm.trans (Nat.le_succ m)))
  have : Module.Finite K ((H 1).obj (F (m + 1)) : Type u) := finite _
  have : Module.Finite K ((H 1).obj (Abelian.image (f m)) : Type u) := finiteImage m hmN
  have : Mono ((sections.rightDerived 1).map (quotientSequence m).f) :=
    (ModuleCat.mono_iff_injective _).2
      (OrzechProperty.bijective_of_surjective_of_finrank_le
        ((H 1).map (Abelian.image.ι (f m))).hom
        ((ModuleCat.epi_iff_surjective _).1 (epiFromImage m hmN))
        ((dimensionBounds m hmN).2.trans sameDim.le)).1
  have δzero : DerivedPlus.rightDerivedδ sections (quotientExact m) 0 1 rfl = 0 :=
    zero_of_comp_mono _ (DerivedPlus.rightDerivedδ_comp_map sections (quotientExact m) 0 1 rfl)
  have : Epi ((sections.rightDerived 0).map (quotientSequence m).g) :=
    (DerivedPlus.rightDerived_exact₃ sections (quotientExact m) 0 1 rfl).epi_f δzero
  let e := sections.rightDerivedZeroIsoSelf
  have eq : sections.map (quotientSequence m).g =
      e.inv.app (quotientSequence m).X₂ ≫
        (sections.rightDerived 0).map (quotientSequence m).g ≫ e.hom.app (quotientSequence m).X₃ := by
    simp
  change Epi (sections.map (quotientSequence m).g)
  rw [eq]
  infer_instance

end Langlands.Cohomology.ArtinComparison
