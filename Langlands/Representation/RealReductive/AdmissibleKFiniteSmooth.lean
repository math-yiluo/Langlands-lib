import Langlands.Representation.RealReductive.LieDerivativeFrechetLinearity
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmooth
import Langlands.Representation.RealReductive.Induction
import Langlands.Analysis.GardingVectors
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.ProductExpChart

/-! # `K`-finite vectors of admissible Fréchet representations are smooth -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Topology Filter
open Langlands.Analysis

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

attribute [local instance] FrechetRepresentation.isScalarTower_real

section Smooth

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : FrechetRepresentation.{v, w} G}

theorem hasLieDerivativeFrechet_zero (X : R.lieAlgebra) : HasLieDerivativeFrechet R π X 0 0 := by
  unfold HasLieDerivativeFrechet
  simp only [map_zero, sub_self, smul_zero]
  exact tendsto_const_nhds

/-- If for every `v ∈ P` and every `X ∈ 𝔤` some `w ∈ P` is the Lie derivative of `v` along `X`
(`HasLieDerivativeFrechet R π X v w`), then every vector of `P` is smooth. -/
theorem le_smoothVectorsFrechet (P : Submodule ℂ π.Space)
    (hP : ∀ v ∈ P, ∀ X : R.lieAlgebra, ∃ w ∈ P, HasLieDerivativeFrechet R π X v w) :
    P ≤ smoothVectorsFrechet R π := by
  have hmem : ∀ v ∈ P, ∀ Xs : List R.lieAlgebra, iteratedLieDerivativeFrechet R π Xs v ∈ P := by
    intro v hv Xs
    induction Xs with
    | nil => exact hv
    | cons X Xs ih =>
      obtain ⟨w, hw, hvw⟩ := hP _ ih X
      rw [iteratedLieDerivativeFrechet_cons, hvw.lieDerivativeFrechet_eq]
      exact hw
  intro v hv
  rw [mem_smoothVectorsFrechet_iff]
  intro Xs
  refine ⟨fun X => ?_, continuous_orbit π.continuous_action _⟩
  obtain ⟨w, -, hvw⟩ := hP _ (hmem v hv Xs) X
  rw [iteratedLieDerivativeFrechet_cons, hvw.lieDerivativeFrechet_eq]
  exact hvw

/-- If for every generator `v ∈ s` and every `X ∈ 𝔤` some `w` in the span of `s` is the Lie
derivative of `v` along `X`, then the same holds for every vector `v` of the span of `s`. -/
theorem exists_hasLieDerivativeFrechet_of_mem_span {s : Set π.Space}
    (hs : ∀ v ∈ s, ∀ X : R.lieAlgebra, ∃ w ∈ Submodule.span ℂ s,
      HasLieDerivativeFrechet R π X v w)
    {v : π.Space} (hv : v ∈ Submodule.span ℂ s) (X : R.lieAlgebra) :
    ∃ w ∈ Submodule.span ℂ s, HasLieDerivativeFrechet R π X v w := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hs x hx X
  | zero => exact ⟨0, zero_mem _, hasLieDerivativeFrechet_zero X⟩
  | add x y _ _ hx hy =>
    obtain ⟨w₁, hw₁, h₁⟩ := hx
    obtain ⟨w₂, hw₂, h₂⟩ := hy
    exact ⟨w₁ + w₂, add_mem hw₁ hw₂, h₁.add h₂⟩
  | smul z x _ hx =>
    obtain ⟨w, hw, h⟩ := hx
    exact ⟨z • w, Submodule.smul_mem _ z hw, h.const_smul z⟩

end Smooth


section KFinite

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **`K`-finite vectors of an admissible Fréchet representation are smooth** (Knapp 1986,
Prop. 8.5). -/
theorem kFiniteVectors_le_smoothVectorsFrechet (R : RealReductiveGroup 𝔸 G)
    (π : FrechetRepresentation.{v, w} G) (hadm : IsAdmissibleLC π.action R.maximalCompact) :
    Langlands.Archimedean.kFiniteVectors π.linearRepresentation R.maximalCompact ≤
      smoothVectorsFrechet R π := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace R.maximalCompact := RealReductiveGroup.maximalCompactMeasurableSpace R
  have : BorelSpace R.maximalCompact := ⟨rfl⟩
  have : T2Space G := R.isEmbedding.t2Space
  have : LocallyCompactSpace 𝔸ˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  have : LocallyCompactSpace G := R.isClosedEmbedding.locallyCompactSpace
  set μ : Measure G := Measure.haar
  set ν : Measure R.maximalCompact := R.maximalCompactHaar
  set j : G →* 𝔸 := (Units.coeHom 𝔸).comp R.toUnits with hjdef
  set ι : R.maximalCompact →* G := R.maximalCompact.subtype
  set σ : R.maximalCompact →* (π.Space →L[ℂ] π.Space) := π.action.comp ι with hσdef
  have hπ : Continuous fun p : G × π.Space => π.action p.1 p.2 := π.continuous_action
  have hι : Continuous ι := continuous_subtype_val
  have hσ : Continuous fun p : R.maximalCompact × π.Space => σ p.1 p.2 :=
    hπ.comp ((hι.comp continuous_fst).prodMk continuous_snd)
  have hji : IsInducing j :=
    Units.isOpenEmbedding_val.isInducing.comp R.isEmbedding.isInducing
  have hj : Continuous j := hji.continuous
  have hjp : ∀ C : Set 𝔸, IsCompact C → C ⊆ {a | IsUnit a} → IsCompact (j ⁻¹' C) := by
    intro C hC hCu
    have hC' : IsCompact ((Units.val : 𝔸ˣ → 𝔸) ⁻¹' C) := by
      rw [Units.isOpenEmbedding_val.isInducing.isCompact_preimage_iff]
      · exact hC
      · intro a ha
        obtain ⟨u, rfl⟩ := hCu ha
        exact ⟨u, rfl⟩
    exact R.isClosedEmbedding.isCompact_preimage hC'
  have hadm' : ∀ (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      FiniteDimensional ℂ (intertwinersOf σ d τ) := by
    intro d τ hτ
    obtain ⟨q, hq, hqe⟩ : ∃ q : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] π.Space), FiniteDimensional ℂ q ∧
        ∀ T, T ∈ q ↔ T ∈ intertwinersOf σ d τ :=
      ⟨_, hadm d τ hτ, fun T => Iff.rfl⟩
    exact Submodule.finiteDimensional_of_le (fun T hT => (hqe T).2 hT)
  set S : Submodule ℂ π.Space := Submodule.span ℂ
    {y | ∃ (F : 𝔸 → ℂ) (w : π.Space), IsGardingTest F ∧ y = gardingVector μ π.action j F w}
  set s : Set π.Space := {y | ∃ (F : 𝔸 → ℂ) (w : π.Space) (c : C(R.maximalCompact, ℂ)), IsGardingTest F ∧
    y = compactAverage ν σ c (gardingVector μ π.action j F w)} with hsdef
  set P : Submodule ℂ π.Space := Submodule.span ℂ s
  have hclos : ∀ y : π.Space, y ∈ S.topologicalClosure := by
    intro y
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine closure_mono ?_ (mem_closure_gardingVector (μ := μ) hπ hji hjp y)
    rintro _ ⟨F, hF, rfl⟩
    exact Submodule.subset_span ⟨F, y, hF, rfl⟩
  have hSP : ∀ c : C(R.maximalCompact, ℂ), ∀ y ∈ S, compactAverage ν σ c y ∈ P := by
    intro c y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨F, w, hF, rfl⟩ := hy
      exact Submodule.subset_span ⟨F, w, c, hF, rfl⟩
    | zero =>
      have h0 := compactAverage_smul (μ := ν) hσ c 0 (0 : π.Space)
      rw [zero_smul, zero_smul] at h0
      rw [h0]
      exact P.zero_mem
    | add y₁ y₂ _ _ h₁ h₂ =>
      rw [compactAverage_add hσ]
      exact P.add_mem h₁ h₂
    | smul a y _ h =>
      rw [compactAverage_smul hσ]
      exact P.smul_mem a h
  have hgen : ∀ v ∈ s, ∀ X : R.lieAlgebra, ∃ w ∈ P, HasLieDerivativeFrechet R π X v w := by
    rintro _ ⟨F, w, c, hF, rfl⟩ X
    have he : ∀ t : ℝ, j (R.exp (t • X)) = NormedSpace.exp (t • (X : 𝔸)) := by
      intro t
      rw [hjdef, MonoidHom.comp_apply, Units.coeHom_apply, R.coe_toUnits_exp]
      rfl
    refine ⟨_, ?_, tendsto_compactAverage_gardingVector (μ := μ) (ν := ν) ι hπ hj hjp hι hF
      (e := fun t => R.exp (t • X)) he c w⟩
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
    exact ⟨_, w, _, hF.leftDeriv _, rfl⟩
  intro x hx
  have hxo : IsOrbitFinite σ x := hx
  have hxP : x ∈ P := mem_of_isOrbitFinite_of_mem_closure (μ := ν) hσ hadm' hxo S P
    (fun k y _ => hclos _) (hclos x) hSP
  exact le_smoothVectorsFrechet P
    (fun v hv X => exists_hasLieDerivativeFrechet_of_mem_span hgen hv X) hxP

end KFinite


section Subspaces

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The Harish-Chandra space of an admissible representation is its space of `K`-finite
vectors. -/
theorem harishChandraSpace_eq_kFiniteVectors (hadm : IsAdmissibleLC π.action R.maximalCompact) :
    harishChandraSpace R π =
      Langlands.Archimedean.kFiniteVectors π.linearRepresentation R.maximalCompact :=
  inf_eq_left.2 (kFiniteVectors_le_smoothVectorsFrechet R π hadm)

include R in
/-- `G` is Hausdorff, as it embeds in the units of `𝔸`. -/
theorem t2Space_group : T2Space G := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  exact R.isEmbedding.t2Space

theorem continuous_action_maximalCompact :
    Continuous fun p : R.maximalCompact × π.Space =>
      (π.action.comp R.maximalCompact.subtype) p.1 p.2 :=
  π.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- Admissibility in the form used by the averaging lemmas: if `π` is admissible, then for every
continuous matrix representation `τ` of `K` the space `intertwinersOf` of intertwiners from `τ` into
the restriction of `π` to `K` is finite-dimensional. -/
theorem finiteDimensional_intertwinersOf (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) :
    FiniteDimensional ℂ (intertwinersOf (π.action.comp R.maximalCompact.subtype) d τ) := by
  obtain ⟨q, hq, hqe⟩ : ∃ q : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] π.Space), FiniteDimensional ℂ q ∧
      ∀ T, T ∈ q ↔ T ∈ intertwinersOf (π.action.comp R.maximalCompact.subtype) d τ :=
    ⟨_, hadm d τ hτ, fun T => Iff.rfl⟩
  exact Submodule.finiteDimensional_of_le (fun T hT => (hqe T).2 hT)

/-- If `f : K →* 𝔹` is an injective continuous homomorphism from a topological group into a
finite-dimensional normed real algebra, then any two distinct points of `K` are separated by a
left-finite continuous function `K → ℂ` (a coordinate of `f`). -/
theorem exists_isLeftFinite_ne {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹]
    (f : K →* 𝔹) (hf : Continuous f) (hinj : Function.Injective f) (x y : K) (hxy : x ≠ y) :
    ∃ c : C(K, ℂ), IsLeftFinite c ∧ c x ≠ c y := by
  set b := Module.finBasis ℝ 𝔹
  let cf : (𝔹 →ₗ[ℝ] ℝ) → C(K, ℂ) := fun ℓ =>
    ⟨fun k => (ℓ (f k) : ℂ),
      Complex.continuous_ofReal.comp ((LinearMap.continuous_of_finiteDimensional ℓ).comp hf)⟩
  have hspan : ∀ ℓ, cf ℓ ∈ Submodule.span ℂ (Set.range fun i => cf (b.coord i)) := by
    intro ℓ
    have h : cf ℓ = ∑ i, (ℓ (b i) : ℂ) • cf (b.coord i) := by
      ext k
      simp only [cf, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
      conv_lhs => rw [← b.sum_repr (f k)]
      simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i => cf (b.coord i))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i => cf (b.coord i))
  have hleft : ∀ ℓ, IsLeftFinite (cf ℓ) := by
    intro ℓ
    unfold IsLeftFinite
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ (Set.range fun i => cf (b.coord i))) (Submodule.span_le.2 ?_)
    rintro _ ⟨h, rfl⟩
    have h' : (cf ℓ).comp ⟨fun k => h⁻¹ * k, continuous_const.mul continuous_id⟩ =
        cf (ℓ ∘ₗ LinearMap.mulLeft ℝ (f h⁻¹)) := by
      ext k
      simp [cf, map_mul]
    show (cf ℓ).comp ⟨fun k => h⁻¹ * k, continuous_const.mul continuous_id⟩ ∈ _
    rw [h']
    exact hspan _
  have hne : f x ≠ f y := hinj.ne hxy
  obtain ⟨i, hi⟩ : ∃ i, b.repr (f x) i ≠ b.repr (f y) i := by
    by_contra hcon
    exact hne (b.ext_elem fun i => not_not.1 fun h => hcon ⟨i, h⟩)
  refine ⟨cf (b.coord i), hleft _, ?_⟩
  simpa [cf, Module.Basis.coord_apply] using hi

/-- Left-finite functions separate the points of the maximal compact subgroup. -/
theorem exists_isLeftFinite_ne_maximalCompact (x y : R.maximalCompact) (hxy : x ≠ y) :
    ∃ c : C(R.maximalCompact, ℂ), IsLeftFinite c ∧ c x ≠ c y := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  refine exists_isLeftFinite_ne ((Units.coeHom 𝔸).comp (R.toUnits.comp R.maximalCompact.subtype))
    (Units.continuous_val.comp (R.isEmbedding.continuous.comp continuous_subtype_val)) ?_ x y hxy
  intro a a' h
  exact Subtype.val_injective (R.toUnits_injective (Units.ext h))

/-- **Density of `K`-finite vectors**: the `K`-finite vectors of a closed `G`-invariant subspace `W`
are dense in `W` (Knapp 1986, printed p. 212: the paragraph preceding Theorem 8.9, and the proof of
Corollary 8.10). -/
theorem topologicalClosure_inf_kFiniteVectors (W : Submodule ℂ π.Space)
    (hW : IsClosed (W : Set π.Space)) (hWG : ∀ (g : G), ∀ w ∈ W, π.action g w ∈ W) :
    (W ⊓ Langlands.Archimedean.kFiniteVectors π.linearRepresentation
      R.maximalCompact).topologicalClosure = W := by
  have := t2Space_group R
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ inf_le_left hW
  · intro w hw
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine closure_mono ?_ (mem_closure_isOrbitFinite R.maximalCompactHaar
      (continuous_action_maximalCompact R π) (exists_isLeftFinite_ne_maximalCompact R) W hW
      (fun k w hw => hWG k w hw) hw)
    rintro x ⟨hxo, hxW⟩
    exact ⟨hxW, hxo⟩

/-- **Recovery of a `K`-stable space of `K`-finite vectors from its closure**: for admissible
`π`, `closure U ∩ V_K = U` (the equality `Ū₀ ∩ V₀ = U₀` in the statement of Knapp 1986,
Corollary 8.10, printed p. 212). -/
theorem topologicalClosure_inf_kFiniteVectors_of_le
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (U : Submodule ℂ π.Space)
    (hUK : U ≤ Langlands.Archimedean.kFiniteVectors π.linearRepresentation R.maximalCompact)
    (hUσ : ∀ k : R.maximalCompact, ∀ u ∈ U, π.action k u ∈ U) :
    U.topologicalClosure ⊓
      Langlands.Archimedean.kFiniteVectors π.linearRepresentation R.maximalCompact = U := by
  have := t2Space_group R
  apply le_antisymm
  · rintro x ⟨hxU, hxK⟩
    set σ := π.action.comp R.maximalCompact.subtype with hσdef
    have hσ := continuous_action_maximalCompact R π
    refine mem_of_isOrbitFinite_of_mem_closure (μ := R.maximalCompactHaar) hσ
      (finiteDimensional_intertwinersOf R π hadm) hxK U U ?_ hxU ?_
    · intro k y hy
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hy ⊢
      exact map_mem_closure (σ k).continuous hy fun u hu => hUσ k u hu
    · intro c y hy
      set F := Submodule.span ℂ (Set.range fun k : R.maximalCompact => σ k y) with hFdef
      have : FiniteDimensional ℂ F := hUK hy
      have hF : F ≤ U := Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hUσ k y hy)
      refine hF (compactAverage_mem hσ F (Submodule.closed_of_finiteDimensional F) ?_ c
        (Submodule.subset_span ⟨1, by simp⟩))
      intro k z hz
      have hle : F ≤ F.comap (σ k : π.Space →ₗ[ℂ] π.Space) := by
        rw [hFdef, Submodule.span_le]
        rintro _ ⟨k', rfl⟩
        exact Submodule.subset_span ⟨k * k', by simp [map_mul]⟩
      exact hle hz
  · exact fun u hu => ⟨Submodule.le_topologicalClosure U hu, hUK hu⟩

/-- **Closed invariant subspaces give `(𝔤, K)`-submodules** (Knapp 1986, printed p. 212: the
paragraph preceding Theorem 8.9, and the proof of Corollary 8.10). Let `(ρ, dπ)` be a Harish-Chandra
module structure on the Harish-Chandra space of `π` (its smooth `K`-finite vectors). If `W` is a
closed `G`-invariant subspace, its preimage in the Harish-Chandra space is stable under every `ρ k`
and every `dπ X`. -/
theorem harishChandra_comap_invariant
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (hHC : IsHarishChandraModuleOf R π ρ dπ) (W : Submodule ℂ π.Space)
    (hW : IsClosed (W : Set π.Space)) (hWG : ∀ (g : G), ∀ w ∈ W, π.action g w ∈ W) :
    (∀ (k : R.maximalCompact), ∀ x ∈ W.comap (harishChandraSpace R π).subtype,
        ρ k x ∈ W.comap (harishChandraSpace R π).subtype) ∧
      (∀ (X : R.complexLieAlgebra), ∀ x ∈ W.comap (harishChandraSpace R π).subtype,
        dπ X x ∈ W.comap (harishChandraSpace R π).subtype) := by
  refine ⟨fun k x hx => ?_, fun X x hx => ?_⟩
  · rw [Submodule.mem_comap, Submodule.subtype_apply, hHC.1 k x]
    exact hWG k x hx
  · rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
    induction X using TensorProduct.inductionOn with
    | tmul z Y =>
      have hz : z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, map_smul, LinearMap.smul_apply]
      refine Submodule.smul_mem _ z ?_
      rw [Submodule.mem_comap, Submodule.subtype_apply, hHC.2.1 Y x]
      have hsm : (x : π.Space) ∈ smoothVectorsFrechet R π := x.2.2
      rw [mem_smoothVectorsFrechet_iff] at hsm
      have hd := (hsm []).1 Y
      rw [iteratedLieDerivativeFrechet_cons, iteratedLieDerivativeFrechet_nil] at hd
      refine hW.mem_of_tendsto hd (Eventually.of_forall fun t => ?_)
      exact W.smul_of_tower_mem _ (W.sub_mem (hWG _ _ hx) hx)
    | add A B hA hB =>
      rw [map_add, LinearMap.add_apply]
      exact add_mem hA hB

end Subspaces

end Langlands.RealReductive
