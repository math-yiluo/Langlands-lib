import Langlands.Representation.RealReductive.ExteriorAdjointRepresentation
import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Mathlib.RepresentationTheory.Irreducible

/-! # Irreducible adjoint subquotients with lowest weight `-2ρ` -/

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean

set_option autoImplicit false

universe u v s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private theorem lie_mem_of_hasDerivAt_coefficient
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hd : ∀ (X : R.lieAlgebra) (x : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t : ℝ => ℓ (ρ (R.exp (t • X)) x)) (ℓ (d ((1 : ℂ) ⊗ₜ[ℝ] X) x)) 0)
    (S : Subrepresentation ρ) (Y : R.complexLieAlgebra) (x : V) (hx : x ∈ S) :
    d Y x ∈ S := by
  change d Y x ∈ S.toSubmodule
  induction Y using TensorProduct.inductionOn with
  | add Y Z hY hZ =>
    simpa only [map_add, LinearMap.add_apply] using S.toSubmodule.add_mem hY hZ
  | tmul a X =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, LinearMap.smul_apply]
    apply S.toSubmodule.smul_mem
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S.toSubmodule _).mp
    intro ℓ hℓ
    have hzero : (fun t : ℝ => ℓ (ρ (R.exp (t • X)) x)) = fun _ => 0 :=
      funext fun t => (S.toSubmodule.mem_dualAnnihilator ℓ).mp hℓ _
        (S.apply_mem_toSubmodule (R.exp (t • X)) hx)
    have h := hd X x ℓ
    rw [hzero] at h
    exact h.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))

/-- A group-invariant subspace inherits a Lie action that differentiates the group
action on matrix coefficients along real exponentials. -/
def subrepresentationLieActionOfExpDerivative
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hd : ∀ (X : R.lieAlgebra) (x : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t : ℝ => ℓ (ρ (R.exp (t • X)) x)) (ℓ (d ((1 : ℂ) ⊗ₜ[ℝ] X) x)) 0)
    (S : Subrepresentation ρ) : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule :=
  HarishChandraPair.restrictLieAction d S.toSubmodule (R.lie_mem_of_hasDerivAt_coefficient d hd S)

omit [IsTopologicalGroup G] in
private theorem continuous_subrepresentation_coefficient
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hc : ∀ (x : V) (ℓ : Module.Dual ℂ V), Continuous fun g => ℓ (ρ g x))
    (S : Subrepresentation ρ)
    (x : S.toSubmodule) (ℓ : Module.Dual ℂ S.toSubmodule) :
    Continuous fun g => ℓ (S.toRepresentation g x) := by
  obtain ⟨φ, hφ⟩ := ℓ.exists_extend
  rw [← hφ]
  exact hc x φ

private theorem hasDerivAt_subrepresentation_coefficient
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hd : ∀ (X : R.lieAlgebra) (x : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t : ℝ => ℓ (ρ (R.exp (t • X)) x)) (ℓ (d ((1 : ℂ) ⊗ₜ[ℝ] X) x)) 0)
    (S : Subrepresentation ρ)
    (X : R.lieAlgebra) (x : S.toSubmodule) (ℓ : Module.Dual ℂ S.toSubmodule) :
    HasDerivAt (fun t : ℝ => ℓ (S.toRepresentation (R.exp (t • X)) x))
      (ℓ (R.subrepresentationLieActionOfExpDerivative d hd S ((1 : ℂ) ⊗ₜ[ℝ] X) x)) 0 := by
  obtain ⟨φ, hφ⟩ := ℓ.exists_extend
  rw [← hφ]
  exact hd X x φ

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem exists_coatom_subrepresentation
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hV : Nontrivial V) :
    ∃ S : Subrepresentation ρ, IsCoatom S := by
  let : WellFoundedGT (Submodule ℂ V) := (inferInstance : IsNoetherian ℂ V).wf
  let e : Subrepresentation ρ ↪o Submodule ℂ V :=
    OrderEmbedding.ofMapLEIff Subrepresentation.toSubmodule (by intros; rfl)
  let : WellFoundedGT (Subrepresentation ρ) := e.wellFoundedGT
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hbot : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    have hmem : x ∈ (⊥ : Subrepresentation ρ) := h ▸ Submodule.mem_top
    have hmem' : x ∈ (⊥ : Submodule ℂ V) := hmem
    exact hx (by simpa using hmem')
  obtain ⟨S, hS, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subrepresentation ρ)).resolve_left hbot
  exact ⟨S, hS⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem quotient_irreducible_of_isCoatom
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (S : Subrepresentation ρ) (hS : IsCoatom S) :
    S.quotient.IsIrreducible := by
  have hproper : S.toSubmodule ≠ ⊤ := fun h =>
    hS.1 (Subrepresentation.toSubmodule_injective h)
  let : Nontrivial (V ⧸ S.toSubmodule) := Submodule.Quotient.nontrivial_iff.mpr hproper
  have hbot : (⊥ : Subrepresentation S.quotient) ≠ ⊤ := fun h =>
    bot_ne_top (congrArg Subrepresentation.toSubmodule h)
  let : Nontrivial (Subrepresentation S.quotient) := ⟨⟨⊥, ⊤, hbot⟩⟩
  constructor
  intro W
  let U : Subrepresentation ρ := {
    toSubmodule := W.toSubmodule.comap S.toSubmodule.mkQ
    apply_mem_toSubmodule g _ hx := W.apply_mem_toSubmodule g hx }
  have hle : S ≤ U := by
    intro x hx
    change Submodule.Quotient.mk x ∈ W.toSubmodule
    rw [(Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr hx]
    exact W.toSubmodule.zero_mem
  rcases hS.le_iff.mp hle with hU | hU
  · right
    apply Subrepresentation.toSubmodule_injective
    ext z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S.toSubmodule z
    change x ∈ U.toSubmodule ↔ _
    rw [hU]
    change x ∈ (⊤ : Submodule ℂ V) ↔ _
    exact ⟨fun _ => Submodule.mem_top, fun _ => Submodule.mem_top⟩
  · left
    apply Subrepresentation.toSubmodule_injective
    ext z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S.toSubmodule z
    change x ∈ U.toSubmodule ↔ Submodule.Quotient.mk x = 0
    rw [hU, Submodule.Quotient.mk_eq_zero]

/-- An irreducible quotient of a finite-dimensional orbit span comes with a
surjective Lie intertwiner on which the generating vector survives. -/
theorem exists_irreducibleQuotientOfOrbitSpan_withMap
    {V : Type s} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hc : ∀ (x : V) (ℓ : Module.Dual ℂ V), Continuous fun g => ℓ (ρ g x))
    (hd : ∀ (X : R.lieAlgebra) (x : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t : ℝ => ℓ (ρ (R.exp (t • X)) x)) (ℓ (d ((1 : ℂ) ⊗ₜ[ℝ] X) x)) 0)
    (f : V) (hf : f ≠ 0) :
    let S := FiniteVectors.orbitSubrepresentation ρ f
    ∃ (W : Type s) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρW : Representation ℂ G W) (dW : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
      (p : S.toSubmodule →ₗ[ℂ] W),
      ρW.IsIrreducible ∧
      (∀ (z : W) (ℓ : Module.Dual ℂ W), Continuous fun g => ℓ (ρW g z)) ∧
      (∀ (X : R.lieAlgebra) (z : W) (ℓ : Module.Dual ℂ W),
        HasDerivAt (fun t : ℝ => ℓ (ρW (R.exp (t • X)) z)) (ℓ (dW ((1 : ℂ) ⊗ₜ[ℝ] X) z)) 0) ∧
      p ⟨f, FiniteVectors.self_mem_orbitSpan ρ f⟩ ≠ 0 ∧ Function.Surjective p ∧
      ∀ Y x, p (R.subrepresentationLieActionOfExpDerivative d hd S Y x) = dW Y (p x) := by
  let S := FiniteVectors.orbitSubrepresentation ρ f
  let z : S.toSubmodule := ⟨f, FiniteVectors.self_mem_orbitSpan ρ f⟩
  have hz : z ≠ 0 := fun h => hf (congrArg Subtype.val h)
  let : Nontrivial S.toSubmodule := ⟨⟨z, 0, hz⟩⟩
  obtain ⟨T, hT⟩ := exists_coatom_subrepresentation S.toRepresentation inferInstance
  let dS := R.subrepresentationLieActionOfExpDerivative d hd S
  let hdT : ∀ X, T.toSubmodule ≤ T.toSubmodule.comap (dS X) :=
    fun X x hx =>
      R.lie_mem_of_hasDerivAt_coefficient dS
        (R.hasDerivAt_subrepresentation_coefficient d hd S) T X x hx
  let dW := quotientLieAction dS T.toSubmodule hdT
  refine ⟨↥S.toSubmodule ⧸ T.toSubmodule, inferInstance, inferInstance, inferInstance,
    T.quotient, dW, T.toSubmodule.mkQ, quotient_irreducible_of_isCoatom T hT, ?_, ?_, ?_,
    Submodule.Quotient.mk_surjective T.toSubmodule, fun _ _ => rfl⟩
  · intro y ℓ
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T.toSubmodule y
    exact continuous_subrepresentation_coefficient hc S x (ℓ.comp T.toSubmodule.mkQ)
  · intro X y ℓ
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T.toSubmodule y
    exact R.hasDerivAt_subrepresentation_coefficient d hd S X x (ℓ.comp T.toSubmodule.mkQ)
  · intro h
    have hzT : z ∈ T := (Submodule.Quotient.mk_eq_zero T.toSubmodule).mp h
    apply hT.1
    apply top_unique
    rintro ⟨x, hx⟩ htop
    clear htop
    change x ∈ Submodule.span ℂ (Set.range fun g => ρ g f) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      exact T.apply_mem_toSubmodule g hzT
    | zero => exact T.toSubmodule.zero_mem
    | add x y _ _ hx hy => exact T.toSubmodule.add_mem hx hy
    | smul a x _ hx => exact T.toSubmodule.smul_mem a hx

/-- In the irreducible quotient, the generating vector is nonzero and retains
its Lie eigenvector equations. -/
theorem exists_irreducibleQuotientOfOrbitSpan
    {V : Type s} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hc : ∀ (x : V) (ℓ : Module.Dual ℂ V), Continuous fun g => ℓ (ρ g x))
    (hd : ∀ (X : R.lieAlgebra) (x : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t : ℝ => ℓ (ρ (R.exp (t • X)) x)) (ℓ (d ((1 : ℂ) ⊗ₜ[ℝ] X) x)) 0)
    (f : V) (hf : f ≠ 0) :
    ∃ (W : Type s) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρW : Representation ℂ G W) (dW : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (fW : W),
      ρW.IsIrreducible ∧
      (∀ (z : W) (ℓ : Module.Dual ℂ W), Continuous fun g => ℓ (ρW g z)) ∧
      (∀ (X : R.lieAlgebra) (z : W) (ℓ : Module.Dual ℂ W),
        HasDerivAt (fun t : ℝ => ℓ (ρW (R.exp (t • X)) z)) (ℓ (dW ((1 : ℂ) ⊗ₜ[ℝ] X) z)) 0) ∧
      fW ≠ 0 ∧ ∀ Y (c : ℂ), d Y f = c • f → dW Y fW = c • fW := by
  obtain ⟨W, _, _, _, ρW, dW, p, hi, hcW, hdW, hpz, _, hp⟩ :=
    R.exists_irreducibleQuotientOfOrbitSpan_withMap d hc hd f hf
  let S := FiniteVectors.orbitSubrepresentation ρ f
  let z : S.toSubmodule := ⟨f, FiniteVectors.self_mem_orbitSpan ρ f⟩
  refine ⟨W, inferInstance, inferInstance, inferInstance, ρW, dW, p z, hi, hcW, hdW, hpz, ?_⟩
  intro Y c hY
  have h : R.subrepresentationLieActionOfExpDerivative d hd S Y z = c • z := Subtype.ext hY
  rw [← hp, h, map_smul]

/-- The orbit span of the negative-root wedge has an irreducible quotient in
which its image is a nonzero lowest weight vector of weight `-2ρ`. The Lie
action differentiates the continuous group coefficients along real exponentials. -/
theorem exists_irreducibleLowestWeightRepresentation
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W) (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W),
      ρ.IsIrreducible ∧
      (∀ (z : W) (ℓ : Module.Dual ℂ W), Continuous fun g => ℓ (ρ g z)) ∧
      (∀ (X : R.lieAlgebra) (z : W) (ℓ : Module.Dual ℂ W),
        HasDerivAt (fun t : ℝ => ℓ (ρ (R.exp (t • X)) z)) (ℓ (d ((1 : ℂ) ⊗ₜ[ℝ] X) z)) 0) ∧
      ∃ f : W, f ≠ 0 ∧
        (∀ X : 𝔱, d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) f = (-((2 • rho Δ) X)) • f) ∧
        ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), d Y f = 0 := by
  obtain ⟨f, hf, hweight, hnegative⟩ := R.exists_lowestWeightVector_exteriorAdjoint h𝔱 hΔ
  let q := (R.positiveRootsFinset h𝔱 hΔ).card
  obtain ⟨W, _, _, _, ρ, d, fW, hi, hc, hd, hfW, hW⟩ :=
    R.exists_irreducibleQuotientOfOrbitSpan (R.exteriorAdjointLieHom q)
      (R.continuous_exteriorAdjoint_coefficient q) (R.hasDerivAt_exteriorAdjoint_exp_coefficient q)
      f hf
  refine ⟨W, inferInstance, inferInstance, inferInstance, ρ, d, hi, hc, hd, fW, hfW,
    fun X => hW _ _ (hweight X), fun α hα Y hY => ?_⟩
  simpa using hW Y 0 (by simpa using hnegative α hα Y hY)

end Langlands.RealReductive.RealReductiveGroup
