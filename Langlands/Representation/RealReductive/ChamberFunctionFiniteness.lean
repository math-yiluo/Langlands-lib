import Langlands.Representation.RealReductive.OpenChamberDetection
import Langlands.Representation.RealReductive.SmoothCentralBitranslation
import Langlands.Representation.RealReductive.UniformChamberJetUniqueness

/-! # Finite-dimensional spaces with prescribed compact and central data -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local instance chamberFinitenessNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance chamberFinitenessNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance chamberFinitenessExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "S" => R.smoothScalarFunctions
local notation "K" => R.maximalCompact
local notation "D" => R.smoothScalarRightEnveloping

/-- At a cofinite central ideal, a smooth function space on which all
compact bitranslations are linear combinations of a fixed finite set
of bitranslations has finite dimension. -/
def ChamberFunctionFinitenessStatement : Prop :=
  P.IsMinimal → ∀ A : Ideal R.envelopingCenter,
    Module.Finite ℂ (R.envelopingCenter ⧸ A) →
    ∀ (V : Submodule ℂ S) (n : ℕ) (k : Fin n → K × K),
      (∀ f : V, A ≤ compactTranslateSmoothAnnihilator (f : S).property) →
      (∀ a : K × K, ∃ c : Fin n → ℂ, ∀ f : V,
        biTranslate (a.1 : G) (a.2 : G) ((f : S) : G → ℂ) =
          ∑ i, c i • biTranslate ((k i).1 : G) ((k i).2 : G) ((f : S) : G → ℂ)) →
      FiniteDimensional ℂ V

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem chamberFunctionFiniteness : ChamberFunctionFinitenessStatement P := by
  classical
  intro hP A hA V n k hann hspan
  let b := Module.finBasis ℝ P.splitPart
  obtain ⟨N, hN⟩ := P.uniformChamberJetUniqueness b hP A hA
  let I := Fin (Module.finrank ℝ P.splitPart)
  let H₀ : {H : P.splitPart // H ∈ P.openPositiveChamber} :=
    ⟨P.regularElement, fun _ h => h.2⟩
  let Q : BoundedSplitMonomial I N → S →ₗ[ℂ] ℂ := fun a =>
    ((LinearMap.proj (P.splitPartExp H₀ : G)).comp (S).subtype).comp
      (D (P.chamberSplitLift b (MvPolynomial.monomial a 1)))
  let B (i : Fin n) : S →ₗ[ℂ] S := R.smoothScalarBiTranslate ((k i).1 : G) ((k i).2 : G)
  let T : V →ₗ[ℂ] BoundedSplitMonomial I N × Fin n → ℂ :=
    LinearMap.pi fun (a, i) => (Q a).comp ((B i).comp V.subtype)
  have hker (f : V) (hf : T f = 0) : f = 0 := by
    let F : G → ℂ := ((f : S) : G → ℂ)
    let W := compactTranslateSpace R F
    let hF := (f : S).property
    let M := Submodule.span ℂ (Set.range fun i : Fin n =>
      biTranslate ((k i).1 : G) ((k i).2 : G) F)
    have hWM : W ≤ M := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      obtain ⟨c, hc⟩ := hspan a
      change biTranslate (a.1 : G) (a.2 : G) ((f : S) : G → ℂ) ∈ M
      rw [hc f]
      exact Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    let : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    let : FiniteDimensional ℂ W :=
      FiniteDimensional.of_injective (Submodule.inclusion hWM) (Submodule.inclusion_injective hWM)
    have hWZ (a : BoundedSplitMonomial I N) (w : W) : P.chamberSplitJet hF b a w H₀ = 0 := by
      let j := compactTranslateSmoothInclusion (R := R) (f := F) hF
      let L := (Q a).comp j
      change L w = 0
      let lift (u : K × K) : W := ⟨biTranslate (u.1 : G) (u.2 : G) F,
        Submodule.subset_span ⟨u, rfl⟩⟩
      have hL (i : Fin n) : L (lift (k i)) = 0 := by
        have h := congrFun hf (a, i)
        change Q a (B i (f : S)) = 0 at h
        exact h
      have hw : w ∈ Submodule.span ℂ (Set.range fun i : Fin n => lift (k i)) := by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hWM w.property)
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c, Subtype.ext ?_⟩
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using hc
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
      simp only [map_sum, map_smul, hL, smul_zero, Finset.sum_const_zero]
    have hvalues := hN hF (hann f) H₀ hWZ
    have hz : F = 0 := P.openChamberDetection hP F hF.continuous fun k₁ k₂ H hH =>
      hvalues ⟨H, hH⟩ ⟨biTranslate (k₁ : G) (k₂ : G) F,
        Submodule.subset_span ⟨(k₁, k₂), rfl⟩⟩
    exact Subtype.ext (Subtype.ext hz)
  refine FiniteDimensional.of_injective T (fun x y h => sub_eq_zero.mp (hker (x - y) ?_))
  exact (map_sub T x y).trans (sub_eq_zero.mpr h)

end Langlands.RealReductive.ParabolicPair
