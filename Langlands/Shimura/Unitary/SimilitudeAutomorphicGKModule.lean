import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Automorphic.CuspidalArchimedeanGenericComponentReduction

/-! # Stable subspaces of automorphic forms are `(𝔤, K_∞)`-modules

Let `D : CentralSimpleUnitaryData E K A n` with Harris charts `C`, and let `𝒜(GG)` be the
automorphic forms `D.automorphicForms C`, with the right translation action of `K_∞`
(`D.automorphicKAction C`) and the action of `𝔤_ℂ` by right derivatives
(`D.automorphicLie C`). This module proves that every subspace `W` of `𝒜(GG)` stable under
both actions is a `(𝔤, K_∞)`-module for the pair `D.archimedeanPair C`
(`isGKModule_restrict`): its vectors are `K_∞`-finite, the matrix coefficients
`k ↦ ℓ(k · v)` are continuous for every linear form `ℓ`, the derivative of `t ↦ ℓ(γ(t) · v)`
at `0` along a tangent curve `γ` with tangent vector `x` is `ℓ(x · v)`, and `K_∞` normalizes
the Lie action through `Ad`.

Two auxiliary facts are proved on the way:

* `exists_finset_apply_eq_zero`: on a finite-dimensional space of functions, evaluation at
  finitely many points is injective;
* `hasDerivAt_mul_of_tangent`: for a smooth function `f` on `GG(ℝ)` and a curve `γ` with
  `γ(0) = 1` whose algebra coordinate has derivative `X ∈ 𝔤` at `0`, the derivative of
  `t ↦ f(g γ(t))` at `0` is the right derivative `(R_X f)(g)`.

See `SimilitudeAutomorphicGKModule.md`.
-/

noncomputable section

open scoped TensorProduct Topology
open NumberField Algebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Point evaluations on finite-dimensional spaces of functions -/

section PointSeparation

variable {X M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **Finitely many points separate a finite-dimensional space of functions.** If
`ev : M → (X → ℂ)` is linear and injective and `S ≤ M` is finite-dimensional, there is a finite
set `t ⊆ X` such that an element of `S` whose image vanishes on `t` is zero. -/
theorem exists_finset_apply_eq_zero (ev : M →ₗ[ℂ] (X → ℂ)) (hev : Function.Injective ev)
    (S : Submodule ℂ M) [Module.Finite ℂ S] :
    ∃ t : Finset X, ∀ f ∈ S, (∀ x ∈ t, ev f x = 0) → f = 0 := by
  classical
  let evx (x : X) : M →ₗ[ℂ] ℂ := (LinearMap.proj x).comp ev
  let Kt (t : Finset X) : Submodule ℂ S := ⨅ x ∈ t, LinearMap.ker ((evx x).comp S.subtype)
  have hK (t : Finset X) (f : S) : f ∈ Kt t ↔ ∀ x ∈ t, ev f.1 x = 0 := by
    simp only [Kt, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
    rfl
  obtain ⟨_, ⟨t, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range Kt) ⟨Kt ∅, ∅, rfl⟩
  refine ⟨t, fun f hf ht => hev ?_⟩
  rw [map_zero]
  funext x
  have hle : Kt (insert x t) ≤ Kt t := fun w hw =>
    (hK t w).mpr fun y hy => (hK _ w).mp hw y (Finset.mem_insert_of_mem hy)
  have heq : Kt (insert x t) = Kt t := eq_of_le_of_not_lt hle (hmin _ ⟨insert x t, rfl⟩)
  have hf' : (⟨f, hf⟩ : S) ∈ Kt (insert x t) := by
    rw [heq]
    exact (hK t _).mpr ht
  exact (hK _ _).mp hf' x (Finset.mem_insert_self x t)

/-- Evaluation at the points of a finite set, as a linear map. -/
def finsetEvaluation (ev : M →ₗ[ℂ] (X → ℂ)) (t : Finset X) : M →ₗ[ℂ] (t → ℂ) :=
  (LinearMap.pi fun x : t => LinearMap.proj (x : X)).comp ev

@[simp] theorem finsetEvaluation_apply (ev : M →ₗ[ℂ] (X → ℂ)) (t : Finset X) (f : M) (x : t) :
    finsetEvaluation ev t f x = ev f x :=
  rfl

/-- On a finite-dimensional space `S` of functions, every linear form factors through the
evaluation at finitely many points: there are a finite set `t` and a linear form `L` on
`ℂ^t` with `ℓ f = L (f|_t)` for `f ∈ S`. -/
theorem exists_finset_linearMap_eq (ev : M →ₗ[ℂ] (X → ℂ)) (hev : Function.Injective ev)
    (S : Submodule ℂ M) [Module.Finite ℂ S] (ℓ : M →ₗ[ℂ] ℂ) :
    ∃ (t : Finset X) (L : (t → ℂ) →ₗ[ℂ] ℂ), ∀ f ∈ S, ℓ f = L (finsetEvaluation ev t f) := by
  obtain ⟨t, ht⟩ := exists_finset_apply_eq_zero ev hev S
  let e : S →ₗ[ℂ] (t → ℂ) := (finsetEvaluation ev t).comp S.subtype
  have he : LinearMap.ker e = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    refine ht f.1 f.2 fun x hx => ?_
    have := congrFun hf ⟨x, hx⟩
    simpa [e] using this
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective e he
  refine ⟨t, (ℓ.comp S.subtype).comp r, fun f hf => ?_⟩
  have h := LinearMap.congr_fun hr ⟨f, hf⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h ⊢
  change ℓ f = ℓ (S.subtype (r (e ⟨f, hf⟩)))
  rw [h]
  rfl

end PointSeparation

namespace CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Archimedean Langlands.Automorphic

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-! ### Derivatives along tangent curves -/

variable {D C} in
/-- **Right derivatives along tangent curves.** Let `f` be smooth on `GG(ℝ)` and `γ` a curve
in `GG(ℝ)` with `γ(0) = 1` whose algebra coordinate has derivative `X` at `0` (tested against
every real linear form). Then `t ↦ f(g γ(t))` has derivative `(R_X f)(g)` at `0`. -/
theorem hasDerivAt_mul_of_tangent {f : D.rationalInvolution.Points ℝ → ℂ}
    (hf : D.rationalInvolution.IsSmoothReal f) (g : D.rationalInvolution.Points ℝ)
    {γ : ℝ → D.rationalInvolution.Points ℝ} (hγ0 : γ 0 = 1) (X : D.realLieAlgebra)
    (hγ : ∀ ℓ : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ,
      HasDerivAt (fun t => ℓ (γ t).realElement) (ℓ (X : ℝ ⊗[ℚ] A)) 0) :
    HasDerivAt (fun t => f (g * γ t)) (D.rightDerivative C X f g) 0 := by
  let c := D.realCoordinates
  obtain ⟨Ω, F, hΩ, hg, hF, hfF⟩ := hf _ c g
  have hc : HasDerivAt (fun t : ℝ => c (g.realElement * (γ t).realElement))
      (c (g.realElement * (X : ℝ ⊗[ℚ] A))) 0 := by
    rw [hasDerivAt_pi]
    intro i
    have h := hγ ((LinearMap.proj i ∘ₗ c.toLinearMap) ∘ₗ LinearMap.mulLeft ℝ g.realElement)
    simpa using h
  have hc0 : c g.realElement = c (g.realElement * (γ 0).realElement) := by
    rw [hγ0]
    congr 1
    simp [Points.realElement]
  have hFd : HasFDerivAt F (fderiv ℝ F (c g.realElement)) (c g.realElement) :=
    ((hF.contDiffAt (hΩ.mem_nhds hg)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq 0 hFd hc hc0
  rw [rightDerivative_eq_of_localModel hΩ hF hfF X hg]
  apply hcomp.congr_of_eventuallyEq
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c (g.realElement * (γ t).realElement) ∈ Ω :=
    hc.continuousAt.preimage_mem_nhds (by rw [← hc0]; exact hΩ.mem_nhds hg)
  filter_upwards [hev] with t ht
  have ht' : c (g * γ t).realElement ∈ Ω := by rwa [Points.realElement_mul]
  rw [hfF _ ht', Points.realElement_mul]
  rfl

/-! ### Finite vectors, continuity and derivatives on automorphic forms -/

/-- The inclusion of the automorphic forms into all functions on `GG(ℝ) × GG(𝔸_f)`. -/
abbrev automorphicEvaluation : D.automorphicForms C →ₗ[ℂ] (D.AdelicPoints → ℂ) :=
  (D.automorphicForms C).subtype

theorem automorphicEvaluation_injective : Function.Injective (D.automorphicEvaluation C) :=
  Subtype.val_injective

@[simp] theorem automorphicKAction_apply_coe (k : D.archimedeanCentralizer C)
    (φ : D.automorphicForms C) (p : D.AdelicPoints) :
    ((D.automorphicKAction C k φ : D.automorphicForms C) : D.AdelicPoints → ℂ) p =
      (φ : D.AdelicPoints → ℂ) (p.1 * k, p.2) :=
  D.realTranslation_apply_coe (k : D.rationalInvolution.Points ℝ) (D.automorphicToSmooth C φ) p

@[simp] theorem automorphicLie_one_tmul_apply_coe (X : D.realLieAlgebra)
    (φ : D.automorphicForms C) (p : D.AdelicPoints) :
    ((D.automorphicLie C ((1 : ℂ) ⊗ₜ[ℝ] X) φ : D.automorphicForms C) : D.AdelicPoints → ℂ) p =
      D.rightDerivative C X (fun x => (φ : D.AdelicPoints → ℂ) (x, p.2)) p.1 := by
  change ((D.smoothLinear C ((1 : ℂ) ⊗ₜ[ℝ] X) (D.automorphicToSmooth C φ) :
    D.smoothFunctions) : D.AdelicPoints → ℂ) p = _
  rw [smoothLinear_tmul, one_smul]
  rfl

/-- Every automorphic form is `K_∞`-finite for the action on automorphic forms. -/
theorem isFiniteVector_automorphicKAction (φ : D.automorphicForms C) :
    FiniteVectors.IsFiniteVector (D.automorphicKAction C) φ := by
  have hφ : FiniteVectors.IsFiniteVector (D.archimedeanTranslation C) (D.automorphicToSmooth C φ) :=
    ((D.mem_smoothAutomorphicForms_iff C _).mp (D.automorphicToSmooth_mem C φ)).2.2.1
  let T : (D.automorphicKAction C).IntertwiningMap (D.archimedeanTranslation C) :=
    { toLinearMap := D.automorphicToSmooth C
      isIntertwining' := fun _ => rfl }
  exact (FiniteVectors.isFiniteVector_map_iff T (D.automorphicToSmooth_injective C) φ).mp hφ

/-- Orbit maps of automorphic forms under `K_∞` have continuous point values. -/
theorem continuous_automorphicKAction_apply (φ : D.automorphicForms C) (p : D.AdelicPoints) :
    Continuous fun k : D.archimedeanCentralizer C =>
      ((D.automorphicKAction C k φ : D.automorphicForms C) : D.AdelicPoints → ℂ) p := by
  have : Module.Finite ℚ A := D.finite_rat
  have hs := KottwitzReal.continuous_of_isSmoothReal D.rationalInvolution
    (smoothFunctions_isSmoothReal (D.automorphicToSmooth C φ) p.2)
  simp only [automorphicKAction_apply_coe]
  exact hs.comp ((continuous_const.mul continuous_id).comp continuous_subtype_val)

/-! ### The `(𝔤, K_∞)`-module structure -/

variable {D C}

/-- **Stable subspaces of automorphic forms are `(𝔤, K_∞)`-modules.** A subspace `W` of the
automorphic forms stable under right translation by `K_∞` and under the right derivatives of
`𝔤_ℂ` is a `(𝔤, K_∞)`-module for the pair `D.archimedeanPair C`, with the restricted actions. -/
theorem isGKModule_restrict {W : Submodule ℂ (D.automorphicForms C)}
    (hW : PlaceComponent.IsStable (D.automorphicKAction C) (D.automorphicLie C) W) :
    (D.archimedeanPair C).IsGKModule (V := W) (PlaceComponent.restrictCompact hW)
      (PlaceComponent.restrictLie hW) := by
  let ev : W →ₗ[ℂ] (D.AdelicPoints → ℂ) := (D.automorphicEvaluation C).comp W.subtype
  have hev : Function.Injective ev := fun a b h =>
    Subtype.ext (D.automorphicEvaluation_injective C h)
  refine ⟨fun v => ?_, fun v ℓ => ?_, fun γ x hγ v ℓ => ?_, fun k x v => ?_⟩
  · exact PlaceComponent.isFiniteVector_restrictCompact hW v
      (D.isFiniteVector_automorphicKAction C v)
  · -- continuity through finitely many point values
    let S := FiniteVectors.orbitSpan (PlaceComponent.restrictCompact hW) v
    have : Module.Finite ℂ S := PlaceComponent.isFiniteVector_restrictCompact hW v
      (D.isFiniteVector_automorphicKAction C v)
    obtain ⟨t, L, hL⟩ := exists_finset_linearMap_eq (M := W) ev hev S ℓ
    have heq : (fun k : D.archimedeanCentralizer C => ℓ (PlaceComponent.restrictCompact hW k v)) =
        fun k => L (finsetEvaluation ev t (PlaceComponent.restrictCompact hW k v)) :=
      funext fun k => hL _ (FiniteVectors.action_mem_orbitSpan _ k v)
    rw [heq]
    refine (LinearMap.continuous_of_finiteDimensional L).comp (continuous_pi fun p => ?_)
    exact D.continuous_automorphicKAction_apply C v p.1
  · -- derivatives along tangent curves
    obtain ⟨hγ0, X, rfl, hγX⟩ := hγ
    let ρ := PlaceComponent.restrictCompact hW
    let πW := PlaceComponent.restrictLie hW
    let S := FiniteVectors.orbitSpan ρ v ⊔ Submodule.span ℂ {πW ((1 : ℂ) ⊗ₜ[ℝ] X) v}
    have h1 : Module.Finite ℂ (FiniteVectors.orbitSpan ρ v) :=
      PlaceComponent.isFiniteVector_restrictCompact hW v (D.isFiniteVector_automorphicKAction C v)
    have : Module.Finite ℂ S := Module.Finite.iff_fg.mpr
      ((Module.Finite.iff_fg.mp h1).sup (Submodule.fg_span_singleton _))
    obtain ⟨t, L, hL⟩ := exists_finset_linearMap_eq (M := W) ev hev S ℓ
    have heq : (fun s : ℝ => ℓ (ρ (γ s) v)) =
        fun s => L (finsetEvaluation ev t (ρ (γ s) v)) :=
      funext fun s => hL _ (Submodule.mem_sup_left (FiniteVectors.action_mem_orbitSpan _ _ v))
    have hval : ℓ (πW ((1 : ℂ) ⊗ₜ[ℝ] X) v) =
        L (finsetEvaluation ev t (πW ((1 : ℂ) ⊗ₜ[ℝ] X) v)) :=
      hL _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    rw [heq, hval]
    have hpi : HasDerivAt (fun s : ℝ => finsetEvaluation ev t (ρ (γ s) v))
        (finsetEvaluation ev t (πW ((1 : ℂ) ⊗ₜ[ℝ] X) v)) 0 := by
      rw [hasDerivAt_pi]
      intro p
      have hs := smoothFunctions_isSmoothReal (D.automorphicToSmooth C (v : D.automorphicForms C))
        p.1.2
      have h := hasDerivAt_mul_of_tangent (C := C) hs p.1.1
        (γ := fun s => ((γ s : D.archimedeanCentralizer C) : D.rationalInvolution.Points ℝ))
        (by rw [hγ0]; rfl) X hγX
      simpa [ev, ρ, πW] using h
    exact ((LinearMap.toContinuousLinearMap L).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hpi
  · -- covariance
    apply Subtype.ext
    exact D.automorphicKAction_automorphicLie_apply C k x v

end CentralSimpleUnitaryData

end Langlands.Shimura
