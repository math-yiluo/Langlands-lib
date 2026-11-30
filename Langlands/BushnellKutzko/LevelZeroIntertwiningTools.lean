import Langlands.BushnellKutzko.RelativeSplittingDichotomy
import Langlands.BushnellKutzko.RepresentationIntertwining
import Langlands.Representation.Tensor.FiniteProperties

/-! # Tools for the intertwining of an inflated cuspidal representation of `U(𝔅)`

Schur's bound for two irreducible complex representations, irreducibility of an external
tensor power, the translate `g 𝓛` of a lattice chain by an `E`-linear automorphism, and the
triviality of a layer reduction on the first unit subgroup.
-/

noncomputable section

open ValuativeRel IsLocalRing
open scoped BigOperators

namespace Langlands.BushnellKutzko.LevelZeroIntertwining

universe uF uE uV

section Representations

/-- **Schur.** The space of intertwining maps between two irreducible complex representations,
the first of them finite-dimensional, has dimension at most one. -/
theorem finrank_intertwiningMap_le_one {G : Type*} [Monoid G] {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₁]
    (ρ₁ : Representation ℂ G W₁) (ρ₂ : Representation ℂ G W₂)
    [ρ₁.IsIrreducible] [ρ₂.IsIrreducible] :
    Module.finrank ℂ (Representation.IntertwiningMap ρ₁ ρ₂) ≤ 1 := by
  classical
  by_cases h : ∃ T₀ : Representation.IntertwiningMap ρ₁ ρ₂, T₀ ≠ 0
  · obtain ⟨T₀, hT₀⟩ := h
    have hbij := (Representation.IsIrreducible.bijective_or_eq_zero T₀).resolve_right hT₀
    have hnt : Nontrivial W₁ := by
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      apply hT₀
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      rw [Subsingleton.elim v 0]
      simp
    refine finrank_le_one T₀ fun T => ?_
    let E0 : W₁ ≃ₗ[ℂ] W₂ := LinearEquiv.ofBijective T₀.toLinearMap hbij
    let S : Module.End ℂ W₁ := E0.symm.toLinearMap ∘ₗ T.toLinearMap
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue S
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    refine ⟨c, ?_⟩
    have hTv : T v = c • T₀ v := by
      have h1 : E0 (S v) = T v := E0.apply_symm_apply (T v)
      rw [hv.apply_eq_smul, map_smul] at h1
      exact h1.symm
    have hker : (T - c • T₀) v = 0 := by
      change T v - c • T₀ v = 0
      rw [hTv, sub_self]
    have hz := (Representation.IsIrreducible.injective_or_eq_zero (T - c • T₀)).resolve_left
      (fun hinj => hv.2 (hinj (hker.trans (map_zero _).symm)))
    exact (sub_eq_zero.mp hz).symm
  · push Not at h
    refine finrank_le_one 0 fun T => ⟨0, ?_⟩
    rw [h T, smul_zero]

/-- The external tensor power of an irreducible finite-dimensional complex representation is
irreducible. -/
theorem isIrreducible_tensorPower {H : Type*} [Group H] {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (σ₀ : Representation ℂ H W) (h : σ₀.IsIrreducible)
    (e : ℕ) : (tensorPowerRepresentation σ₀ e).IsIrreducible := by
  have : σ₀.IsIrreducible := h
  have hS : ∀ _ : Fin e, ∀ φ : σ₀.IntertwiningMap σ₀,
      ∃ c : ℂ, φ = c • Representation.IntertwiningMap.id σ₀ := by
    intro _ φ
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := σ₀)).2 φ
    refine ⟨c, ?_⟩
    rw [← hc, Algebra.algebraMap_eq_smul_one]
    rfl
  exact FiniteTensor.isIrreducible_external (fun _ : Fin e => σ₀) hS

end Representations

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (𝓛 : LatticeChain 𝒪[F] F V)

/-! ### The translate of a chain by an `E`-linear automorphism -/

/-- An `E`-linear automorphism as an `F`-linear equivalence. -/
def unitEquiv (g : (Module.End E V)ˣ) : V ≃ₗ[F] V :=
  LinearEquiv.ofLinearMap ((g : Module.End E V).restrictScalars F)
    (((g⁻¹ : (Module.End E V)ˣ) : Module.End E V).restrictScalars F)
    (by
      ext v
      change (g : Module.End E V) (((g⁻¹ : (Module.End E V)ˣ) : Module.End E V) v) = v
      rw [← Module.End.mul_apply, Units.mul_inv]
      rfl)
    (by
      ext v
      change ((g⁻¹ : (Module.End E V)ˣ) : Module.End E V) ((g : Module.End E V) v) = v
      rw [← Module.End.mul_apply, Units.inv_mul]
      rfl)

/-- The chain `g 𝓛`, with lattices `g L_i`. -/
def translate (g : (Module.End E V)ˣ) : LatticeChain 𝒪[F] F V :=
  𝓛.linearEquivMap (unitEquiv g)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_translate (g : (Module.End E V)ˣ) (i : ℤ) (x : V) :
    x ∈ (translate 𝓛 g).lattice i ↔
      ((g⁻¹ : (Module.End E V)ˣ) : Module.End E V) x ∈ 𝓛.lattice i :=
  𝓛.mem_linearEquivMap (unitEquiv g) i x

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem apply_mem_translate (g : (Module.End E V)ˣ) {i : ℤ} {v : V} (hv : v ∈ 𝓛.lattice i) :
    (g : Module.End E V) v ∈ (translate 𝓛 g).lattice i := by
  rw [mem_translate, ← Module.End.mul_apply, Units.inv_mul]
  exact hv

/-- The translate of a chain normalized by `E` is normalized by `E`. -/
theorem translate_normalized (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
    (g : (Module.End E V)ˣ) (a : Eˣ) :
    subfieldUnits F E V a ∈ (translate 𝓛 g).stabilizer := by
  change ∀ i, ∃ j, ((translate 𝓛 g).lattice i).map
    (((subfieldUnits F E V a : (Module.End F V)ˣ) : Module.End F V).restrictScalars 𝒪[F]) =
      (translate 𝓛 g).lattice j
  intro i
  have hj := 𝓛.map_lattice_stabilizer ⟨subfieldUnits F E V a, hL a⟩ i
  refine ⟨i + 𝓛.stabilizerValuation ⟨subfieldUnits F E V a, hL a⟩, ?_⟩
  have hgg (v : V) : (g : Module.End E V) (((g⁻¹ : (Module.End E V)ˣ) : Module.End E V) v) = v := by
    rw [← Module.End.mul_apply, Units.mul_inv]
    rfl
  ext x
  rw [Submodule.mem_map, mem_translate, ← hj, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_translate] at hv
    refine ⟨((g⁻¹ : (Module.End E V)ˣ) : Module.End E V) v, hv, ?_⟩
    change (a : E) • ((g⁻¹ : (Module.End E V)ˣ) : Module.End E V) v =
      ((g⁻¹ : (Module.End E V)ˣ) : Module.End E V) ((a : E) • v)
    rw [map_smul]
  · rintro ⟨v', hv', hv'x⟩
    refine ⟨(g : Module.End E V) v', apply_mem_translate 𝓛 g hv', ?_⟩
    change (a : E) • (g : Module.End E V) v' = x
    have h1 : (a : E) • v' = ((g⁻¹ : (Module.End E V)ˣ) : Module.End E V) x := hv'x
    rw [← map_smul, h1, hgg]

/-- An `E`-linear `x` lies in step `s` of the filtration of `g 𝓛` exactly when `g⁻¹ x g` lies
in step `s` of the filtration of `𝓛`. -/
theorem mem_endFiltration_translate (g : (Module.End E V)ˣ) (x : Module.End E V) (s : ℤ) :
    x.restrictScalars F ∈ (translate 𝓛 g).endFiltration s ↔
      ((((g⁻¹ : (Module.End E V)ˣ) : Module.End E V) * x * (g : Module.End E V) :
        Module.End E V)).restrictScalars F ∈ 𝓛.endFiltration s := by
  have hgg (v : V) : (g : Module.End E V) (((g⁻¹ : (Module.End E V)ˣ) : Module.End E V) v) = v := by
    rw [← Module.End.mul_apply, Units.mul_inv]
    rfl
  constructor
  · intro h i v hv
    have h1 := h i ((g : Module.End E V) v) (apply_mem_translate 𝓛 g hv)
    rw [mem_translate] at h1
    exact h1
  · intro h i v hv
    rw [mem_translate] at hv ⊢
    have h1 := h i _ hv
    change ((g⁻¹ : (Module.End E V)ˣ) : Module.End E V)
      (x ((g : Module.End E V) (((g⁻¹ : (Module.End E V)ˣ) : Module.End E V) v))) ∈ _ at h1
    rw [hgg] at h1
    exact h1

/-! ### The layer reduction on the first unit subgroup -/

variable [FiniteDimensional F E] (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)

local notation "kE" => ResidueField (subfieldIntegers F E)

/-- An `E`-linear endomorphism in step `s` of the filtration of `𝓛` lies in step `s` of the
filtration of the chain over the integers of `E`. -/
theorem mem_endFiltration_subfieldChain {x : Module.End E V} {s : ℤ}
    (h : x.restrictScalars F ∈ 𝓛.endFiltration s) :
    x ∈ (𝓛.subfieldChain E hL).endFiltration s :=
  fun i v hv => h i v hv

/-- A layer reduction is trivial on the units congruent to `1` modulo the radical. -/
theorem layerReduction_eq_one {e f : ℕ}
    {b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ))}
    {φ : (𝓛.subfieldChain E hL).unitFiltration 0 →* (Fin e → GeneralLinear f kE)}
    (hφ : IsLayerReduction (𝓛.subfieldChain E hL) ((𝓛.subfieldChain E hL).unitFiltration 0)
      (fun _ hu i _ hv =>
        (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ)
    (u : (𝓛.subfieldChain E hL).unitFiltration 0)
    (h : ((u : (Module.End E V)ˣ) : Module.End E V) - 1 ∈
      (𝓛.subfieldChain E hL).endFiltration 1) : φ u = 1 := by
  funext i
  have h1 : ((φ u i : GeneralLinear f kE) : Matrix (Fin f) (Fin f) kE) = 1 := by
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.one_mulVec]
    obtain ⟨v, hv, hq⟩ := (𝓛.subfieldChain E hL).intervalMk_surjective _ _
      ((b i).equivFun.symm x)
    have hspec := hφ u i v hv
    rw [hq, LinearEquiv.apply_symm_apply] at hspec
    rw [← hspec]
    have h2 : (𝓛.subfieldChain E hL).intervalMk ((i : ℕ) : ℤ) (((i : ℕ) : ℤ) + 1)
        (((u : (Module.End E V)ˣ) : Module.End E V) v)
        ((𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration u.2 _ hv) =
        (𝓛.subfieldChain E hL).intervalMk ((i : ℕ) : ℤ) (((i : ℕ) : ℤ) + 1) v hv := by
      refine ((𝓛.subfieldChain E hL).intervalMk_eq_iff _ _).mpr ?_
      exact h _ v hv
    rw [h2, hq, LinearEquiv.apply_symm_apply]
  exact Units.ext h1

end Langlands.BushnellKutzko.LevelZeroIntertwining
