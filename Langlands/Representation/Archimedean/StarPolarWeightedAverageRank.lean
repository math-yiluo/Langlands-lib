import Langlands.Representation.Archimedean.InterleavedCornerRank
import Langlands.Representation.Archimedean.StarPolarIsotypicIdentity
import Langlands.Representation.Archimedean.UnitaryCoefficientClosure

/-! # Rank bounds for weighted averages in star-polar groups -/

noncomputable section

open MeasureTheory Matrix
open Langlands.Group.StarPolarCyclic

set_option autoImplicit false

namespace Langlands.Archimedean

/-- A self-adjoint average with a weight from a finite-dimensional right-invariant space
has rank at most the dimension of that space in an irreducible unitary representation. -/
theorem finiteDimensional_range_compactAverage_of_isStarPolar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ)
    (hρ : Topology.IsEmbedding ρ) (hS : IsStarPolar (Set.range ρ))
    (K : Subgroup G) (hK : K = unitaryPreimage ρ)
    [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [IsFiniteMeasure ν] [ν.IsMulRightInvariant]
    (P : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ P]
    (hP : ∀ (a : K) (φ : P), φ.val.comp ⟨fun k => k * a, continuous_id.mul continuous_const⟩ ∈ P)
    (φ : P) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* E →L[ℂ] E) (hπ : Continuous fun z : G × E => π z.1 z.2)
    (hu : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hirr : IsTopologicallyIrreducible π) :
    let Q := compactAverage ν (A := fun k : K => π k.val)
      (hπ.comp (continuous_subtype_val.prodMap continuous_id)) φ.val
    Q.adjoint = Q →
      FiniteDimensional ℂ Q.toLinearMap.range ∧
        Module.finrank ℂ Q.toLinearMap.range ≤ Module.finrank ℂ P := by
  subst K
  intro Q hQ
  let σ (d : ℕ) := (testOpHom (ι := ι) d).comp ρ
  have hσ (d : ℕ) : Continuous fun z : G × EuclideanSpace ℂ (Fin d → ι ⊕ ι) => σ d z.1 z.2 :=
    continuous_testOpHom_comp ρ hρ.continuous d
  have hadj (d : ℕ) (g : G) : ∃ g', σ d g' = (σ d g).adjoint := by
    obtain ⟨g', hg'⟩ := hS.star_mem (Set.mem_range_self g)
    refine ⟨g', ?_⟩
    change testOp d (ρ g') = (testOp d (ρ g)).adjoint
    rw [hg', star_eq_conjTranspose, testOp_conjTranspose]
  have hcyclic (d : ℕ) (W : Submodule ℂ (EuclideanSpace ℂ (Fin d → ι ⊕ ι)))
      (hW0 : W ≠ ⊥) (hWinv : InvariantSubmodule (σ d) W) :
      ∃ v, v ≠ 0 ∧
        let U := Submodule.span ℂ (Set.range fun k : unitaryPreimage ρ => σ d k.val v)
        v ∈ U ∧ U ≤ W ∧ InvariantSubmodule (σ d) U := by
    obtain ⟨v, hvW, hv0, hv⟩ := cyclicClaim (Set.range ρ) hS d W hW0 (by
      rintro _ ⟨g, rfl⟩ w hw
      exact hWinv g w hw)
    refine ⟨v, hv0, ?_⟩
    intro U
    have hset : (fun k => testOp d k v) ''
        (Set.range ρ ∩ (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) =
        Set.range fun k : unitaryPreimage ρ => σ d k.val v := by
      ext u
      constructor
      · rintro ⟨_, ⟨⟨g, rfl⟩, hg⟩, rfl⟩
        exact ⟨⟨g, hg⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨ρ k.val, ⟨Set.mem_range_self _, k.property⟩, rfl⟩
    have hU (g : G) : σ d g v ∈ U := by
      have := hv (ρ g) (Set.mem_range_self g)
      rwa [hset] at this
    refine ⟨?_, ?_, ?_⟩
    · have := hU 1
      rwa [map_one, one_apply_eq_self] at this
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact hWinv k.val v hvW
    · intro g x hx
      have hle : U ≤ U.comap (σ d g : _ →ₗ[ℂ] _) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        change σ d g (σ d k.val v) ∈ U
        rw [← mul_apply_eq_comp, ← map_mul]
        exact hU _
      exact hle hx
  have hdetect : CompactCoefficientDetection σ hσ := by
    intro S hcompact L hL h
    refine testCoefficient_detects_zero ρ hρ.continuous S hρ.injective hcompact L hL fun d I J => ?_
    have he : testCoefficient ρ hρ.continuous S d I J =
        CompactAverageKernel.coefficient (σ d) (hσ d) S (EuclideanSpace.single J 1)
          (EuclideanSpace.proj I) := by
      ext g
      change testMatrix d (ρ g.val) I J =
        ∑ J', testMatrix d (ρ g.val) I J' * (EuclideanSpace.single J (1 : ℂ) : _) J'
      simp [PiLp.single_apply]
    rw [he]
    exact h d _ _
  let A := CompactAverageKernel.ofMap ν φ.val ⟨Subtype.val, continuous_subtype_val⟩
  let r := Module.finrank ℂ P * Module.finrank ℂ P + 1
  have hgroup (a b : Fin r → G) :
      interleavedAlternation (fun i => Q * π (b i) * Q) (fun i => Q * π (a i) * Q) = 0 :=
    interleavedAlternation_compactKernel_corner_eq_zero_of_tests σ hσ π hπ hdetect
      A A a b fun d => interleavedAlternation_compactAverages_eq_zero_of_cyclicSubspaces
        (unitaryPreimage ρ) ν (σ d) (hσ d) (hadj d) (hcyclic d) P hP φ φ a b
  apply finrank_range_le_of_interleavedAlternation_eq_zero
  intro X Y
  rw [hQ]
  exact interleavedAlternation_corner_eq_zero_of_coefficientClosure π Q Q hgroup X Y
    (fun i => mem_coefficientClosure_of_irreducible π hu hirr (X i))
    (fun i => mem_coefficientClosure_of_irreducible π hu hirr (Y i))

end Langlands.Archimedean
