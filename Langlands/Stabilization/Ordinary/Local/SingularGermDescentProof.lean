import Langlands.Stabilization.Ordinary.Local.SingularGermDescent
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Singular descent by comparing the higher terms -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Ordinary.Local

theorem singularGermDescent : SingularGermDescentStatement.{u,v,w} := by
  intro A B m C hC F H _ _ hnear hdet g h hg hh K _ d P Q r s hreg
  obtain ⟨hmap, hcomm⟩ := transferGerm A B m C hC F H hnear hdet
  obtain ⟨U, hU, comm⟩ := hcomm g h hg hh
  have hmem (δ : geometricAt B H) : C.dualMap δ.val ∈ geometricAt A F :=
    hmap ⟨δ.val, δ.property, rfl⟩
  let I : geometricAt B H →ₗ[ℂ] geometricAt A F :=
    (C.dualMap.comp (geometricAt B H).subtype).codRestrict _ hmem
  let W : Module.Dual ℂ (geometricAt B H) := ∑ k, d k • Q k
  have hW (δ : geometricAt B H) : W δ = ∑ k, d k * Q k δ := by
    simp only [W, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hcompare : ∀ᶠ i in H, i ∈ m.regular →
      (P (I (projectGerm hh (B.eval i))) = W (projectGerm hh (B.eval i)) ↔
        r i = ∑ k, d k * s k i) := by
    filter_upwards [hreg, hU] with i hi hiU
    intro hiV
    have heval : B.eval i ∈ regularSpan B (U ∩ m.regular) :=
      Submodule.subset_span (Set.mem_image_of_mem B.eval ⟨hiU, hiV⟩)
    have hproj : projectGerm hg (C.dualMap (B.eval i)) = I (projectGerm hh (B.eval i)) :=
      Subtype.ext (comm _ heval)
    specialize hi hiV
    simp only [hproj, mul_add, Finset.sum_add_distrib, ← hW] at hi
    constructor
    · intro e
      rw [e] at hi
      exact add_left_cancel hi
    · intro e
      rw [e] at hi
      exact add_right_cancel hi
  refine ⟨hmem, ?_, ?_⟩
  · intro hsing
    filter_upwards [hcompare] with i hi hiV
    apply (hi hiV).mp
    rw [hW]
    exact hsing _ (hmem _)
  · intro hhigh δ _
    let D := (P.comp I - W).comp (projectGerm hh)
    let V := {i | i ∈ m.regular → D (B.eval i) = 0}
    have hV : V ∈ H := by
      filter_upwards [hcompare, hhigh] with i hi hri hiV
      exact sub_eq_zero.mpr ((hi hiV).mpr (hri hiV))
    have hker : regularSpan B (V ∩ m.regular) ≤ LinearMap.ker D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, ⟨hi, hv⟩, rfl⟩
      exact LinearMap.mem_ker.mpr (hi hv)
    obtain ⟨η, hη, e⟩ := (regularLift B H).2 h hh _ hdet V hV δ.val δ.property
    have he : projectGerm hh η = δ := Subtype.ext e
    have hz : P (I (projectGerm hh η)) - W (projectGerm hh η) = 0 :=
      LinearMap.mem_ker.mp (hker hη)
    rw [he, hW] at hz
    exact sub_eq_zero.mp hz

end Langlands.Stabilization.Ordinary.Local
