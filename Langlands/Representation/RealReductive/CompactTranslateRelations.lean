import Langlands.Representation.RealReductive.ChamberFunctionFiniteness

/-! # Finite-dimensional spaces defined by compact translate relations -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

local instance relationNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance relationNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance relationExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "S" => R.smoothScalarFunctions
local notation "K" => R.maximalCompact
local notation "D" => R.smoothScalarRightEnveloping
local notation "T" => R.smoothScalarBiTranslate

/-- The subspace satisfying a prescribed compact translation table and a system of
homogeneous central equations. -/
def compactRelationSpace (A : Ideal R.envelopingCenter) {n : ℕ} (k : Fin n → K × K)
    (c : K × K → Fin n → ℂ) : Submodule ℂ S where
  carrier := {F | (∀ z ∈ A, D z.val F = 0) ∧
    ∀ a : K × K, T (a.1 : G) (a.2 : G) F =
      ∑ i, c a i • T ((k i).1 : G) ((k i).2 : G) F}
  zero_mem' := by simp
  add_mem' := by
    rintro F J ⟨hF, hF'⟩ ⟨hJ, hJ'⟩
    exact ⟨fun z hz => by rw [map_add, hF z hz, hJ z hz, add_zero], fun a => by
      simp only [map_add, hF' a, hJ' a, smul_add, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro b F ⟨hF, hF'⟩
    refine ⟨fun z hz => by rw [map_smul, hF z hz, smul_zero], fun a => ?_⟩
    rw [map_smul, hF' a, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]

private theorem compactTranslateSmoothAnnihilator_of_center (hR : R.IsInnerType)
    (A : Ideal R.envelopingCenter) (F : S) (hF : ∀ z ∈ A, D z.val F = 0) :
    A ≤ compactTranslateSmoothAnnihilator F.property := by
  intro z hz w
  have hw : compactTranslateSpace R (F : G → ℂ) ≤ (LinearMap.ker (D z.val)).map (S).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    refine ⟨T (a.1 : G) (a.2 : G) F, ?_, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [R.smoothCentralBitranslation hR, hF z hz, map_zero]
  obtain ⟨q, hq, he⟩ := hw w.property
  have heq : q = compactTranslateSmoothInclusion F.property w := Subtype.ext he
  exact heq ▸ (LinearMap.mem_ker.mp hq)

theorem finiteDimensional_compactRelationSpace (hR : R.IsInnerType) (hP : P.IsMinimal)
    (A : Ideal R.envelopingCenter) (hA : Module.Finite ℂ (R.envelopingCenter ⧸ A))
    {n : ℕ} (k : Fin n → K × K) (c : K × K → Fin n → ℂ) :
    FiniteDimensional ℂ (compactRelationSpace A k c) := by
  apply P.chamberFunctionFiniteness hP A hA _ n k
  · exact fun F => compactTranslateSmoothAnnihilator_of_center hR A F.val F.property.1
  · refine fun a => ⟨c a, fun F => ?_⟩
    have he := congrArg (S).subtype (F.property.2 a)
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he

/-- A common finite-dimensional space contains every image under a linear map
commuting with compact bitranslations and preserving homogeneous central equations. -/
theorem exists_finiteDimensional_compactRelationSpace (hR : R.IsInnerType) (hP : P.IsMinimal)
    (F : S) (hz : IsEnvelopingCenterFiniteFunction R (F : G → ℂ))
    (hK : IsKBifiniteFunction R (F : G → ℂ)) :
    ∃ V : Submodule ℂ (G → ℂ), FiniteDimensional ℂ V ∧
      ∀ B : Module.End ℂ S,
        (∀ (a b : K) (w : S), T (a : G) (b : G) (B w) = B (T (a : G) (b : G) w)) →
        (∀ z : R.envelopingCenter, D z.val F = 0 → D z.val (B F) = 0) → (B F : G → ℂ) ∈ V := by
  let A := compactTranslateSmoothAnnihilator F.property
  have hA := finiteDimensional_quotient_compactTranslateSmoothAnnihilator F.property hR hz
  let W := compactTranslateSpace R (F : G → ℂ)
  obtain ⟨b, k, hk⟩ := exists_compactTranslateBasis (F : G → ℂ) hK
  let t (a : K × K) : W := ⟨_, Submodule.subset_span ⟨a, rfl⟩⟩
  let c (a : K × K) := fun i => b.repr (t a) i
  let V := compactRelationSpace A k c
  have : FiniteDimensional ℂ V := finiteDimensional_compactRelationSpace hR hP A hA k c
  refine ⟨V.map (S).subtype, inferInstance, fun B hB hD => ⟨B F, ⟨?_, ?_⟩, rfl⟩⟩
  · intro z hz
    exact hD z (hz ⟨_, mem_compactTranslateSpace (F : G → ℂ)⟩)
  · intro a
    have ht : T (a.1 : G) (a.2 : G) F = ∑ i, c a i • T ((k i).1 : G) ((k i).2 : G) F := by
      apply Subtype.ext
      funext g
      have he := congrArg (compactTranslateEvaluation (F : G → ℂ) g) (b.sum_repr (t a))
      simp only [map_sum, map_smul, compactTranslateEvaluation_apply, hk] at he
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        RealReductiveGroup.smoothScalarBiTranslate_apply, c] using he.symm
    rw [hB, ht, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hB]

end Langlands.RealReductive
