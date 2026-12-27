import Langlands.Endoscopy.Weighted.HeightBlock
import Langlands.Endoscopy.Weighted.TruncationAverage
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-! # Truncation by projected face polytopes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MeasureTheory GMFamily
open scoped Classical ENNReal

section Hull
variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The incidence relation is closed even at configurations of lower affine rank. -/
theorem isClosed_hull_incidence [Fintype I] :
    IsClosed {p : (I → V) × V | p.2 ∈ convexHull ℝ (Set.range p.1)} := by
  let W := Set.Icc (0 : I → ℝ) 1
  have : CompactSpace W := isCompact_iff_compactSpace.mp isCompact_Icc
  let G : Set (((I → V) × V) × W) := {p | (∑ j, p.2.val j) = 1 ∧
    (∑ j, p.2.val j • p.1.1 j) = p.1.2}
  have hc : IsClosed G := by
    refine (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq ?_ (by fun_prop))
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply j).comp (continuous_fst.comp continuous_fst))
  convert! isClosedMap_fst_of_compactSpace G hc using 1
  ext ⟨v, x⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, G, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw, hsum, rfl⟩
    let a : I → ℝ := fun j => if j ∈ s then w j else 0
    have ha : a ∈ W := by
      constructor
      · intro j
        simp only [a, Pi.zero_apply]
        split_ifs with h
        · exact hw j h
        · exact le_rfl
      · intro j
        simp only [a, Pi.one_apply]
        split_ifs with h
        · exact (Finset.single_le_sum hw h).trans_eq hsum
        · exact zero_le_one
    refine ⟨((v, _), ⟨a, ha⟩), ⟨?_, ?_⟩, rfl⟩
    · exact (Finset.sum_ite_mem_eq s w).trans hsum
    · rw [Finset.affineCombination_eq_linear_combination s v w hsum]
      simp only [a, ite_smul, zero_smul]
      exact Finset.sum_ite_mem_eq s (fun j => w j • v j)
  · rintro ⟨⟨⟨y, z⟩, a⟩, ⟨hs, he⟩, h⟩
    cases h
    exact ⟨Finset.univ, a.val, fun j _ => a.property.1 j, hs,
      (Finset.affineCombination_eq_linear_combination _ _ _ hs).trans he⟩

/-- Incidence for a finite list of measurable vertices, allowing repetitions. -/
theorem measurable_hull_incidence [Finite I] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {X : Type*} [MeasurableSpace X] {Y : X → I → V}
    (hY : ∀ i, Measurable fun t => Y t i) :
    MeasurableSet {p : X × V | p.2 ∈ convexHull ℝ (Set.range (Y p.1))} := by
  let _ := Fintype.ofFinite I
  exact ((measurable_pi_iff.mpr hY).comp measurable_fst |>.prodMk measurable_snd)
    (isClosed_hull_incidence (I := I) (V := V)).measurableSet
end Hull

namespace HeightBlock
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} (B : HeightBlock.{u,v,w} a) (R : Finset E) (L : Submodule ℝ E) (Q : Finset E)

/-- Project the negative heights in the chambers refining the face. -/
def faceBody (c : B.C) (t : B.X c) : Set ↥(a ⊓ Lᗮ) :=
  convexHull ℝ (Set.range fun S : {S : parabolics R a // Q ⊆ S.val} =>
    (a ⊓ Lᗮ).orthogonalProjectionOnto (((-(B.H c t)) S.val.val : a) : E))

variable (Γ : Type*) [AddGroup Γ] [AddAction Γ ↥(a ⊓ Lᗮ)]

/-- The integral in one class with the volume replaced by a translated lattice count. -/
def truncatedFace (c : B.C) (ξ : ↥(a ⊓ Lᗮ)) : ℂ :=
  ∫ t, (Truncation.weight Γ (B.faceBody R L Q c t) ξ : ℂ) * B.f c t ∂B.ν c

variable {B R L Q Γ} [MeasurableSpace E] [BorelSpace E]

theorem faceVolume (c : B.C) (t : B.X c) :
    volume.real (B.faceBody R L Q c t) = leviFaceWeight R a L (-(B.H c t)) Q := by
  obtain rfl : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
  rfl

/-- The class term of the measured block is obtained by integrating over the truncation
parameter. The only orbit integral needed for absolute convergence is the face term. -/
theorem integral_truncatedFace [Countable Γ] [MeasurableConstVAdd Γ ↥(a ⊓ Lᗮ)]
    [VAddInvariantMeasure Γ ↥(a ⊓ Lᗮ) volume] {D : Set ↥(a ⊓ Lᗮ)}
    (hD : IsAddFundamentalDomain Γ D volume) (c : B.C) [SFinite (B.ν c)]
    (hH : ∀ S, Measurable fun t => B.H c t S) (hf : Measurable (B.f c))
    (hi : Integrable (B.faceTerm R L Q c) (B.ν c)) :
    Integrable (B.truncatedFace R L Q Γ c) (volume.restrict D) ∧
    (∫ ξ in D, B.truncatedFace R L Q Γ c ξ) = ∫ t, B.faceTerm R L Q c t ∂B.ν c := by
  have hm : MeasurableSet {p : B.X c × ↥(a ⊓ Lᗮ) | p.2 ∈ B.faceBody R L Q c p.1} := by
    unfold faceBody
    refine measurable_hull_incidence
      (Y := fun t : B.X c => fun S : {S : parabolics R a // Q ⊆ S.val} =>
        (a ⊓ Lᗮ).orthogonalProjectionOnto (((-(B.H c t)) S.val.val : a) : E)) ?_
    intro S
    exact (a ⊓ Lᗮ).orthogonalProjectionOnto.continuous.measurable.comp
      (measurable_subtype_coe.comp (hH S.val.val).neg)
  have hp (t : B.X c) : volume (B.faceBody R L Q c t) ≠ ∞ :=
    ((Set.finite_range _).isCompact_convexHull ℝ).measure_lt_top.ne
  have he : (fun t => (volume.real (B.faceBody R L Q c t) : ℂ) * B.f c t) =
      B.faceTerm R L Q c := by funext t; rw [faceVolume]; rfl
  have h := Truncation.integral_average hD hm hp hf (he.symm ▸ hi)
  rw [he] at h
  exact h

end HeightBlock
end Langlands.Endoscopy.Weighted
