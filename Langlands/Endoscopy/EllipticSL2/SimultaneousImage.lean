import Langlands.Endoscopy.EllipticSL2.DilationTransfer
import Langlands.Endoscopy.EllipticSL2.NonarchimedeanImage

/-! # Simultaneous transfer to distinct nonarchimedean elliptic tori in SL₂ -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

section Separation

variable {ι A E : Type*} {V : ι → Type*} [AddCommGroup E] [Module ℂ E]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (D : A → Module.End ℂ E) (T : ∀ i, E →ₗ[ℂ] V i) (χ : ι → A → ℂ)

/-- Finite sums of scalar multiples of differences `D a f - f`. -/
def differences : Submodule ℂ E := Submodule.span ℂ {x | ∃ a f, D a f - f = x}

theorem mem_differences (a : A) (f : E) : D a f - f ∈ differences D :=
  Submodule.subset_span ⟨a,f,rfl⟩

theorem differences_le_ker {W : Type*} [AddCommGroup W] [Module ℂ W]
    (S : E →ₗ[ℂ] W) (h : ∀ a f, S (D a f) = S f) : differences D ≤ LinearMap.ker S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,f,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, h, sub_self]

variable (hT : ∀ i a f, T i (D a f) = χ i a • T i f)
  (hsep : ∀ i j, i ≠ j → ∃ a, χ i a ≠ χ j a) (hnt : ∀ i, ∃ a, χ i a ≠ 1)

include hT hsep hnt in
theorem isolate_target (i : ι) (g : V i) (hg : g ∈ LinearMap.range (T i)) (s : Finset ι) :
    ∃ f ∈ differences D, T i f = g ∧ ∀ j ∈ s, i ≠ j → T j f = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := hnt i
    obtain ⟨f,rfl⟩ := hg
    refine ⟨(χ i a - 1)⁻¹ • (D a f - f), (differences D).smul_mem _ (mem_differences D a f),
      ?_, by simp⟩
    have h : (χ i a - 1) • T i f = χ i a • T i f - T i f := by rw [sub_smul, one_smul]
    rw [map_smul, map_sub, hT, ← h, inv_smul_smul₀ (sub_ne_zero.mpr ha)]
  | @insert j s _ ih =>
    obtain ⟨f,hf,he,hz⟩ := ih
    by_cases hij : i = j
    · subst j
      refine ⟨f,hf,he,fun k hk hne => hz k ?_ hne⟩
      exact (Finset.mem_insert.mp hk).resolve_left (Ne.symm hne)
    obtain ⟨a,ha⟩ := hsep i j hij
    have hD : D a f ∈ differences D := by
      simpa using (differences D).add_mem (mem_differences D a f) hf
    refine ⟨(χ i a - χ j a)⁻¹ • (D a f - χ j a • f),
      (differences D).smul_mem _ ((differences D).sub_mem hD ((differences D).smul_mem _ hf)),
      ?_, ?_⟩
    · rw [map_smul, map_sub, map_smul, hT, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr ha), he]
    · intro k hk hne
      rw [map_smul, map_sub, map_smul, hT]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [sub_self, smul_zero]
      · rw [hz k hk hne, smul_zero, smul_zero, sub_self, smul_zero]

include hT hsep hnt in
theorem realize_family [Finite ι] (g : ∀ i, V i) (hg : ∀ i, g i ∈ LinearMap.range (T i)) :
    ∃ f ∈ differences D, ∀ i, T i f = g i := by
  classical
  let := Fintype.ofFinite ι
  choose f hf he hz using fun i => isolate_target D T χ hT hsep hnt i (g i) (hg i) Finset.univ
  refine ⟨∑ i, f i, (differences D).sum_mem fun i _ => hf i, fun i => ?_⟩
  rw [map_sum, Finset.sum_eq_single i, he]
  · exact fun j _ hne => hz j i (Finset.mem_univ _) hne
  · simp

end Separation

attribute [local instance high] torusTopology
attribute [local instance] LocalGalois.localNormedField torus_isTopologicalGroup

variable {ι : Type*} {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (d : ι → F) [∀ i, Fact (¬ IsSquare (d i))]
  [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] [∀ i, MeasurableSpace (Torus (d i))]
  (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] (dt : ∀ i, Measure (Torus (d i)))
  (L : ι → ℂ) (t : ι → Fˣ)

/-- Transfer of a single test to a family of elliptic tori. -/
def simultaneousTransfer : SchwartzBruhat (SL(2, F)) →ₗ[ℂ] (∀ i, SchwartzBruhat (Torus (d i))) :=
  LinearMap.pi fun i => nonarchimedeanTransfer (d i) μ (dt i) (L i) (t i)

variable [Finite ι] [∀ i, (dt i).IsHaarMeasure]
  (hd : Pairwise fun i j => ¬ IsSquare (d i * d j)) (hL : ∀ i, L i ≠ 0)

include hd hL in
theorem simultaneousTransfer_differences (g : ∀ i, SchwartzBruhat (Torus (d i)))
    (hg : ∀ i z, g i z⁻¹ = g i z) :
    ∃ f ∈ differences (dilateTest (F := F)), simultaneousTransfer d μ dt L t f = g := by
  let T := fun i => nonarchimedeanTransfer (d i) μ (dt i) (L i) (t i)
  let χ := fun i (a : Fˣ) => normWeight (d i) (a : F)
  have hsep (i j : ι) (hij : i ≠ j) : ∃ a, χ i a ≠ χ j a :=
    exists_normWeight_ne (d i) (d j) (hd hij)
  have hnt (i : ι) : ∃ a, χ i a ≠ 1 := by
    obtain ⟨a,ha⟩ := exists_nonNorm (localStatement.1 F (d i)).1
    have h : χ i a = -1 := by
      unfold χ
      rw [normWeight_unit, normSign]
      exact ite_eq_right ha
    exact ⟨a, by rw [h]; norm_num⟩
  have hr (i : ι) : g i ∈ LinearMap.range (T i) := by
    unfold T
    rw [range_nonarchimedeanTransfer _ _ _ _ _ (hL i)]
    exact hg i
  obtain ⟨f,hf,he⟩ := realize_family dilateTest T χ
    (fun i => nonarchimedeanTransfer_dilate _ _ _ _ _) hsep hnt g hr
  exact ⟨f,hf,funext he⟩

include hd hL in
theorem range_simultaneousTransfer : LinearMap.range (simultaneousTransfer d μ dt L t) =
    Submodule.pi Set.univ (fun i => evenTests (d i)) := by
  apply Submodule.ext
  intro g
  constructor
  · rintro ⟨f,rfl⟩ i _
    exact nonarchimedeanTransfer_inv μ (dt i) (L i) (t i) f
  · intro hg
    obtain ⟨f,_,he⟩ := simultaneousTransfer_differences d μ dt L t hd hL g
      (fun i => hg i (Set.mem_univ _))
    exact ⟨f,he⟩

include hd hL in
theorem simultaneousTransfer_prescribe (f₀ : SchwartzBruhat (SL(2, F)))
    (g : ∀ i, SchwartzBruhat (Torus (d i))) (hg : ∀ i z, g i z⁻¹ = g i z) :
    ∃ f, simultaneousTransfer d μ dt L t f = g ∧
      f - f₀ ∈ differences (dilateTest (F := F)) := by
  let T := simultaneousTransfer d μ dt L t
  have h (i : ι) (z : Torus (d i)) : (g - T f₀) i z⁻¹ = (g - T f₀) i z := by
    have he : T f₀ i z⁻¹ = T f₀ i z := nonarchimedeanTransfer_inv μ (dt i) (L i) (t i) f₀ z
    exact congrArg₂ (· - ·) (hg i z) he
  obtain ⟨b,hb,he⟩ := simultaneousTransfer_differences d μ dt L t hd hL _ h
  refine ⟨b + f₀, ?_, by rwa [add_sub_cancel_right]⟩
  change T (b + f₀) = g
  rw [map_add, show T b = g - T f₀ from he, sub_add_cancel]

end Langlands.Endoscopy.EllipticSL2
