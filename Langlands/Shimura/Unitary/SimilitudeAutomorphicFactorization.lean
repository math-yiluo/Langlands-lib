import Langlands.Shimura.Unitary.SimilitudeAutomorphicIrreducibleComponent
import Langlands.Automorphic.ArchimedeanTensorEvaluation

/-! # Factorization `π_∞ ⊗ π_f` inside a realized `L²` summand of `GG`

Let `W ⊆ M` be subspaces of a space `V` with an action `κ` of a group `K` and a Lie action `π`,
both stable, and let a group `G` act on `V` commuting with `κ` and `π` and preserving `M`. The
simultaneous `(𝔤, K)`-homomorphisms `W → M` form the multiplicity space
`PlaceComponent.multiplicity`, on which `G` acts by composition
(`PlaceComponent.multiplicityAction`), and the evaluation `W ⊗ Hom(W, M) → V`,
`w ⊗ f ↦ f(w)` (`PlaceComponent.tensorEvaluation`), intertwines `κ ⊗ 1`, `π ⊗ 1` and `1 ⊗ G`
with the actions on `V`; by the Library's Jacobson density argument
(`GKTensorEvaluation.evaluation_injective`) it is injective when `W` is irreducible, admissible,
locally finite and weakly continuous.

Applied to the irreducible admissible subspace `W` of the realization of an irreducible `L²`
summand of the similitude group `GG`
(`exists_isIrreducible_isAdmissible_automorphicFormsRealization`) with `M` the image of the
realization and `G = GG(𝔸_f)`, this gives an irreducible admissible `(𝔤, K_∞)`-module `π_∞`,
a nonzero representation `π_f` of `GG(𝔸_f)`, and an injective intertwining map `π_∞ ⊗ π_f → 𝒜(GG)` (`exists_gkTensor_automorphicFormsRealization`).

See `SimilitudeAutomorphicFactorization.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj Topology
open NumberField CategoryTheory AlgebraicGeometry MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.PlaceComponent

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The multiplicity space and the tensor evaluation, abstractly -/

section Factorization

variable {K : Type*} [Group K] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {κ : Representation ℂ K V} {π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V}
  {G : Type*} [Group G] {σ : Representation ℂ G V}
  {W M : Submodule ℂ V} (hW : IsStable κ π W) (hM : IsStable κ π M)

/-- The simultaneous `K`- and `𝔤`-homomorphisms from a stable subspace `W` to a stable
subspace `M`. -/
abbrev multiplicity :=
  GKTensorEvaluation.Multiplicity (V := W) (W := M) (restrictCompact hW) (restrictLie hW)
    (restrictCompact hM) (restrictLie hM)

variable (hMσ : ∀ (g : G), ∀ x ∈ M, σ g x ∈ M)

/-- The restriction of `σ` to a `σ`-stable subspace. -/
def restrictRepresentation : Representation ℂ G M :=
  (⟨M, fun g _ hx => hMσ g _ hx⟩ : Subrepresentation σ).toRepresentation

@[simp] theorem restrictRepresentation_apply (g : G) (x : M) :
    ((restrictRepresentation hMσ g x : M) : V) = σ g x :=
  rfl

variable (hσκ : ∀ (g : G) (k : K) (x : V), σ g (κ k x) = κ k (σ g x))
  (hσπ : ∀ (g : G) (X : 𝔤) (x : V), σ g (π X x) = π X (σ g x))

include hσκ hσπ in
theorem comp_mem_gkHoms (g : G) (f : W →ₗ[ℂ] M)
    (hf : f ∈ gkHoms (V := W) (W := M) (restrictCompact hW) (restrictLie hW)
      (restrictCompact hM) (restrictLie hM)) :
    (restrictRepresentation hMσ g).comp f ∈ gkHoms (V := W) (W := M) (restrictCompact hW)
      (restrictLie hW) (restrictCompact hM) (restrictLie hM) := by
  obtain ⟨hk, hx⟩ := (mem_gkHoms (V := W) (W := M) _ _ _ _ f).mp hf
  refine (mem_gkHoms (V := W) (W := M) _ _ _ _ _).mpr ⟨fun k v => ?_, fun X v => ?_⟩
  · apply Subtype.ext
    change σ g ((f (restrictCompact hW k v) : M) : V) = κ k (σ g ((f v : M) : V))
    rw [hk]
    exact hσκ g k _
  · apply Subtype.ext
    change σ g ((f (restrictLie hW X v) : M) : V) = π X (σ g ((f v : M) : V))
    rw [hx]
    exact hσπ g X _

/-- **The finite part on the multiplicity space**: `G` acts on the homomorphisms `W → M` by
composition with its action on `M`. -/
def multiplicityAction : Representation ℂ G (multiplicity hW hM) where
  toFun g := (LinearMap.llcomp ℂ W M M (restrictRepresentation hMσ g)).restrict
    fun f hf => comp_mem_gkHoms hW hM hMσ hσκ hσπ g f hf
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simp

theorem multiplicityAction_apply (g : G) (f : multiplicity hW hM) (v : W) :
    (((multiplicityAction hW hM hMσ hσκ hσπ g f : multiplicity hW hM) : W →ₗ[ℂ] M) v : V) =
      σ g (((f : W →ₗ[ℂ] M) v : M) : V) :=
  rfl

/-- **The tensor evaluation** `W ⊗ Hom(W, M) → V`, `w ⊗ f ↦ f(w)`. -/
def tensorEvaluation :=
  M.subtype ∘ₗ GKTensorEvaluation.evaluation (V := W) (W := M) (restrictCompact hW)
    (restrictLie hW) (restrictCompact hM) (restrictLie hM)

theorem tensorEvaluation_tmul (v : W) (f : multiplicity hW hM) :
    tensorEvaluation hW hM (v ⊗ₜ[ℂ] f) = (((f : W →ₗ[ℂ] M) v : M) : V) :=
  rfl

theorem tensorEvaluation_mem (t : W ⊗[ℂ] multiplicity hW hM) : tensorEvaluation hW hM t ∈ M :=
  (GKTensorEvaluation.evaluation (V := W) (W := M) (restrictCompact hW) (restrictLie hW)
    (restrictCompact hM) (restrictLie hM) t).2

theorem tensorEvaluation_compact (k : K) :
    tensorEvaluation hW hM ∘ₗ (restrictCompact hW k).rTensor (multiplicity hW hM) =
      κ k ∘ₗ tensorEvaluation hW hM := by
  apply LinearMap.ext
  intro t
  exact congrArg Subtype.val
    (GKTensorEvaluation.evaluation_compact (V := W) (W := M) _ _ _ _ k t)

theorem tensorEvaluation_lie (X : 𝔤) :
    tensorEvaluation hW hM ∘ₗ (restrictLie hW X).rTensor (multiplicity hW hM) =
      π X ∘ₗ tensorEvaluation hW hM := by
  apply LinearMap.ext
  intro t
  exact congrArg Subtype.val
    (GKTensorEvaluation.evaluation_lie (V := W) (W := M) _ _ _ _ X t)

theorem tensorEvaluation_finite (g : G) :
    tensorEvaluation hW hM ∘ₗ (multiplicityAction hW hM hMσ hσκ hσπ g).lTensor W =
      σ g ∘ₗ tensorEvaluation hW hM := by
  apply TensorProduct.ext'
  intro v f
  rfl

theorem tensorEvaluation_injective [TopologicalSpace K]
    (h : GKModuleDensity.Hyp (restrictCompact hW) (restrictLie hW)) :
    Function.Injective (tensorEvaluation hW hM) :=
  Subtype.val_injective.comp (GKTensorEvaluation.evaluation_injective _ _ _ _ h)

/-- The inclusion of `W` into `M` is a nonzero element of the multiplicity space. -/
theorem nontrivial_multiplicity (hWM : W ≤ M) (hW0 : W ≠ ⊥) : Nontrivial (multiplicity hW hM) := by
  have hmem : Submodule.inclusion hWM ∈ gkHoms (V := W) (W := M) (restrictCompact hW)
      (restrictLie hW) (restrictCompact hM) (restrictLie hM) :=
    (mem_gkHoms (V := W) (W := M) _ _ _ _ _).mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  refine ⟨⟨⟨_, hmem⟩, 0, fun h => hx0 ?_⟩⟩
  have := congrArg (fun f : multiplicity hW hM =>
    (((f : W →ₗ[ℂ] M) ⟨x, hx⟩ : M) : V)) h
  simpa using this

end Factorization

end Langlands.Automorphic.PlaceComponent

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Archimedean Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {d : ℕ}

/-! ### The factorization for a realized `L²` summand -/

set_option maxHeartbeats 1000000 in
/-- **`π_∞ ⊗ π_f` inside a realized `L²` summand.** In the setting of
`exists_isIrreducible_isAdmissible_automorphicFormsRealization`, the realization `Ψ` of the finite
vectors of `V` can be chosen so that there are an irreducible admissible `(𝔤, K_∞)`-module
`(ρ_∞, π_∞)` on `V_∞`, a nonzero representation `π_f` of `GG(𝔸_f)` on `V_f`, and an injective
linear map `V_∞ ⊗ V_f → 𝒜(GG)` into the image of `Ψ` that intertwines `ρ_∞ ⊗ 1`, `π_∞ ⊗ 1`
and `1 ⊗ π_f` with the actions of `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)` on automorphic forms. -/
theorem exists_gkTensor_automorphicFormsRealization (hD : D.IsDivision)
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) (hG : IsConnectedReductive D.rationalGroupScheme)
    (K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme))
    (hK₀ : AdelicGroupPoints.IsMaximalCompactSubgroup ℚ D.rationalGroupScheme K₀)
    (hK₀inf : K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom =
      D.infiniteArchimedeanCompact C)
    {N : ℕ} (rho : MatrixRepresentation D.rationalGroupScheme (Fin N)) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho)
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)))
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ D.rationalGroupScheme centralSplitTorusCharacter hG) V) :
    ∃ Ψ : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀) →ₗ[ℂ] D.automorphicForms C,
      Function.Injective Ψ ∧
      (∀ w, ((w.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) :
          CanonicalQuotient ℚ D.rationalGroupScheme → ℂ)
          =ᵐ[canonicalMeasure ℚ D.rationalGroupScheme] fun q =>
            (Ψ w : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv q.out)) ∧
      (∀ (h : D.rationalInvolution.FiniteAdelicPoints) w,
        ∃ y : ↥(V ⊓ canonicalL2FiniteSubmodule hG K₀),
          (y.val : Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)) =
            canonicalL2BoundedRightAction hG (AdelicGroupPoints.ofFinite ℚ _
              (D.finiteAdelicPointsContinuousEquiv.symm h)) w.val ∧
          Ψ y = D.automorphicFiniteAction C h (Ψ w)) ∧
      ∃ (Vinf : Type) (_ : AddCommGroup Vinf) (_ : Module ℂ Vinf)
        (ρinf : Representation ℂ (D.archimedeanCentralizer C) Vinf)
        (πinf : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Vinf),
        (D.archimedeanPair C).IsGKModule ρinf πinf ∧ IsIrreducibleGKModule ρinf πinf ∧
        IsAdmissibleGKModule ρinf ∧
        ∃ (Vf : Type) (_ : AddCommGroup Vf) (_ : Module ℂ Vf)
          (πf : Representation ℂ D.rationalInvolution.FiniteAdelicPoints Vf)
          (Ξ : Vinf ⊗[ℂ] Vf →ₗ[ℂ] D.automorphicForms C),
          Nontrivial Vf ∧ Function.Injective Ξ ∧
          (∀ k : D.archimedeanCentralizer C,
            Ξ ∘ₗ (ρinf k).rTensor Vf = D.automorphicKAction C k ∘ₗ Ξ) ∧
          (∀ x : D.complexLieAlgebra, Ξ ∘ₗ (πinf x).rTensor Vf = D.automorphicLie C x ∘ₗ Ξ) ∧
          (∀ h : D.rationalInvolution.FiniteAdelicPoints,
            Ξ ∘ₗ (πf h).lTensor Vinf = D.automorphicFiniteAction C h ∘ₗ Ξ) ∧
          LinearMap.range Ξ ≤ LinearMap.range Ψ := by
  obtain ⟨Ψ, W, hΨi, hae, hfin, hMK, hMX, hMf, hWM, hWi, hWa⟩ :=
    D.exists_isIrreducible_isAdmissible_automorphicFormsRealization C hD hr hG K₀ hK₀ hK₀inf rho
      hN hrho hsmooth V hV
  have hMs : PlaceComponent.IsStable (D.automorphicKAction C) (D.automorphicLie C)
      (LinearMap.range Ψ) := ⟨hMK, hMX⟩
  have hW := hWi.2.1
  have hGK := isGKModule_restrict hW
  have hHyp : GKModuleDensity.Hyp (PlaceComponent.restrictCompact hW)
      (PlaceComponent.restrictLie hW) :=
    { irreducible := PlaceComponent.isIrreducibleGKModule_restrict hWi
      admissible := PlaceComponent.isAdmissibleGKModule_restrict hW hWa
      finite := fun v => ⟨FiniteVectors.orbitSpan _ v, FiniteVectors.self_mem_orbitSpan _ v,
        hGK.1 v, fun k _ h =>
          (FiniteVectors.orbitSubrepresentation _ v).apply_mem_toSubmodule k h⟩
      continuous := hGK.2.1 }
  have hσκ : ∀ (h : D.rationalInvolution.FiniteAdelicPoints) (k : D.archimedeanCentralizer C)
      (φ : D.automorphicForms C), D.automorphicFiniteAction C h (D.automorphicKAction C k φ) =
        D.automorphicKAction C k (D.automorphicFiniteAction C h φ) := fun h k φ =>
    LinearMap.congr_fun (D.automorphicFiniteAction_automorphicKAction C h k) φ
  have hσπ := D.automorphicFiniteAction_automorphicLie_apply C
  refine ⟨Ψ, hΨi, hae, hfin, W, inferInstance, inferInstance,
    PlaceComponent.restrictCompact hW, PlaceComponent.restrictLie hW, hGK, hHyp.irreducible,
    hHyp.admissible, PlaceComponent.multiplicity hW hMs,
    GKTensorEvaluation.gkTensorMultiplicityGroup (V := W) (W := LinearMap.range Ψ)
      (PlaceComponent.restrictCompact hW) (PlaceComponent.restrictLie hW)
      (PlaceComponent.restrictCompact hMs) (PlaceComponent.restrictLie hMs), inferInstance,
    PlaceComponent.multiplicityAction hW hMs hMf hσκ hσπ,
    PlaceComponent.tensorEvaluation hW hMs,
    PlaceComponent.nontrivial_multiplicity hW hMs hWM hWi.1,
    PlaceComponent.tensorEvaluation_injective hW hMs hHyp,
    PlaceComponent.tensorEvaluation_compact hW hMs, PlaceComponent.tensorEvaluation_lie hW hMs,
    PlaceComponent.tensorEvaluation_finite hW hMs hMf hσκ hσπ, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact PlaceComponent.tensorEvaluation_mem hW hMs t

end Langlands.Shimura.CentralSimpleUnitaryData
