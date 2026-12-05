import Langlands.Shimura.PEL.HarrisFiniteVectorsNontrivial
import Langlands.Representation.Archimedean.QuasiUnitaryIrreducibleSubmodule
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness
import Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction

/-! # Irreducible `(𝔤, K_∞)`-submodules of representations unitary on `|ν| = 1`

This file proves `HarrisGKSubmoduleStatement`: the `K_∞`-finite vectors of a Hilbert
realization of the Harris similitude group that is unitary on the slice `|ν| = 1` and has a
central character contain an irreducible admissible `(𝔤, K_∞)`-submodule.

The `K_∞`-finite vectors form a quasi-unitary `(𝔤, K_∞)`-module in the sense of
`Langlands.Archimedean.exists_isIrreducible_of_quasiUnitary`:

* every `g` acts by a multiple of an isometry, because `g` is a central scalar times an
  element of the slice `|ν| = 1` (`RealRepresentation.inner_action_action`);
* for `X` in the real Lie algebra, `π(1 ⊗ X)` is skew-adjoint up to a scalar
  (`RealRepresentation.exists_inner_lie_add_inner_lie`): differentiating
  `⟪g_t u, g_t w⟫ = a(t) ⟪u, w⟫` along `g_t = exp(tX)` at `t = 0` gives
  `⟪π X u, w⟫ + ⟪u, π X w⟫ = a'(0) ⟪u, w⟫`;
* the action of `K_∞` on the span of the orbit of a nonzero finite vector, written as a
  continuous matrix representation `τ`, has a nonzero intertwiner into the finite vectors,
  and admissibility makes the space of these intertwiners finite-dimensional.

The irreducible stable subspace produced there is an irreducible admissible
`(𝔤, K_∞)`-module with the restricted actions (`HarishChandraPair.isGKModule_restrict`). -/

noncomputable section

open Algebra NumberField
open Langlands.Archimedean Langlands.Automorphic
open scoped InnerProductSpace TensorProduct Matrix

set_option autoImplicit false
set_option quotPrecheck false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean.HarishChandraPair

variable {K : Type*} [Group K] [TopologicalSpace K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  (P : HarishChandraPair K L) {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {W : Submodule ℂ V}

/-- **Stable subspaces of `(𝔤, K)`-modules.** A subspace of a `(𝔤, K)`-module stable under
`K` and `𝔤` is a `(𝔤, K)`-module with the restricted actions. -/
theorem isGKModule_restrict (h : P.IsGKModule ρ π) (hW : PlaceComponent.IsStable ρ π W) :
    P.IsGKModule (PlaceComponent.restrictCompact hW) (PlaceComponent.restrictLie hW) := by
  obtain ⟨hfin, hcont, hderiv, hcov⟩ := h
  refine ⟨fun v => PlaceComponent.isFiniteVector_restrictCompact hW v (hfin v),
    fun v ℓ => ?_, fun γ X hγ v ℓ => ?_, fun k X v => Subtype.ext (hcov k X v)⟩
  · obtain ⟨g, hg⟩ := LinearMap.exists_extend ℓ
    have heq : (fun k : K => ℓ (PlaceComponent.restrictCompact hW k v)) =
        fun k => g (ρ k v) := funext fun k => by
      rw [← hg]
      rfl
    rw [heq]
    exact hcont v g
  · obtain ⟨g, hg⟩ := LinearMap.exists_extend ℓ
    have heq : (fun t : ℝ => ℓ (PlaceComponent.restrictCompact hW (γ t) v)) =
        fun t => g (ρ (γ t) v) := funext fun t => by
      rw [← hg]
      rfl
    have hval : ℓ (PlaceComponent.restrictLie hW X v) = g (π X v) := by
      rw [← hg]
      rfl
    rw [heq, hval]
    exact hderiv γ X hγ v g

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "K∞" => D.archimedeanCentralizer C

namespace RealRepresentation

variable {D C}

/-- **Quasi-isometries.** For a representation unitary on `|ν| = 1` with central character
`χ`, every `g` multiplies the inner product by `|χ(z_g)|²`, where `g = z_g g₁` with `z_g`
the central scalar `scalarCentral (scale g)` and `g₁ = normalized g` on the slice. -/
theorem inner_action_action (P : RealRepresentation.{u,v,w,h} D C)
    (hP : P.IsUnitaryOnNormOne) (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ P.linearAction χ) (g : G) (x y : P.Space) :
    ⟪P.action g x, P.action g y⟫_ℂ =
      (starRingEnd ℂ (χ (scalarCentral σ (scale σ g)) : ℂ) *
        (χ (scalarCentral σ (scale σ g)) : ℂ)) * ⟪x, y⟫_ℂ := by
  have hg : P.action g = P.action ((scalarCentral σ (scale σ g) : Subgroup.center G) : G) *
      P.action ((normalized σ g : normOne σ) : G) := by
    rw [← map_mul]
    exact congrArg P.action (scalarPoint_mul_normalized σ g).symm
  have hz : ∀ x : P.Space,
      P.action ((scalarCentral σ (scale σ g) : Subgroup.center G) : G) x =
        (χ (scalarCentral σ (scale σ g)) : ℂ) • x := fun x => hχ _ x
  rw [hg, mul_apply_eq_comp, mul_apply_eq_comp, hz, hz,
    inner_smul_left, inner_smul_right, hP (normalized σ g) x y]
  ring

/-- **Skew-adjointness up to a scalar.** For a representation unitary on `|ν| = 1` with a
central character and `X` in the real Lie algebra, there is a constant `c` with
`⟪π(1 ⊗ X) u, w⟫ + ⟪u, π(1 ⊗ X) w⟫ = c ⟪u, w⟫` for all `K_∞`-finite vectors `u, w`. -/
theorem exists_inner_lie_add_inner_lie (P : RealRepresentation.{u,v,w,h} D C)
    (hP : P.IsUnitaryOnNormOne) (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ P.linearAction χ) (X : D.realLieAlgebra) :
    ∃ c : ℂ, ∀ u w : P.finitePart.toSubmodule,
      ⟪P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) u, w⟫_ℂ + ⟪u, P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) w⟫_ℂ =
        c * ⟪u, w⟫_ℂ := by
  have := nontrivial_finitePart D C P hP χ hχ
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : P.finitePart.toSubmodule)
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℂ, ∀ x y : P.Space,
      (fun t : ℝ => ⟪P.action (D.pointsExp C (t • X)) x,
        P.action (D.pointsExp C (t • X)) y⟫_ℂ) = fun t => a t * ⟪x, y⟫_ℂ :=
    ⟨_, fun x y => funext fun t => inner_action_action P hP χ hχ _ x y⟩
  have hd : ∀ u w : P.finitePart.toSubmodule, HasDerivAt
      (fun t : ℝ => ⟪P.action (D.pointsExp C (t • X)) (u : P.Space),
        P.action (D.pointsExp C (t • X)) (w : P.Space)⟫_ℂ)
      (⟪(u : P.Space), (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) w : P.Space)⟫_ℂ +
        ⟪(P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) u : P.Space), (w : P.Space)⟫_ℂ) 0 := by
    intro u w
    have h := (P.differentiates X u).inner ℂ (P.differentiates X w)
    simpa only [zero_smul, D.pointsExp_zero C, map_one, one_apply_eq_self] using h
  have hn : ⟪(u₀ : P.Space), (u₀ : P.Space)⟫_ℂ ≠ 0 :=
    inner_self_ne_zero.mpr fun h => hu₀ (Subtype.ext h)
  refine ⟨(⟪(u₀ : P.Space), (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) u₀ : P.Space)⟫_ℂ +
      ⟪(P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) u₀ : P.Space), (u₀ : P.Space)⟫_ℂ) /
      ⟪(u₀ : P.Space), (u₀ : P.Space)⟫_ℂ, fun u w => ?_⟩
  have e0 := hd u₀ u₀
  have e1 := hd u w
  rw [ha] at e0 e1
  replace e0 := e0.const_mul
    (⟪(u : P.Space), (w : P.Space)⟫_ℂ / ⟪(u₀ : P.Space), (u₀ : P.Space)⟫_ℂ)
  have hfun : (fun t : ℝ => ⟪(u : P.Space), (w : P.Space)⟫_ℂ /
      ⟪(u₀ : P.Space), (u₀ : P.Space)⟫_ℂ * (a t * ⟪(u₀ : P.Space), (u₀ : P.Space)⟫_ℂ)) =
      fun t => a t * ⟪(u : P.Space), (w : P.Space)⟫_ℂ := funext fun t => by
    field_simp
  rw [hfun] at e0
  have huniq := e1.unique e0
  have key : ∀ A B p q c : ℂ, B + A = p / q * c → A + B = c / q * p := by
    intro A B p q c hc
    rw [add_comm, hc]
    ring
  simp only [Submodule.coe_inner]
  exact key _ _ _ _ _ huniq

end RealRepresentation

omit [IsScalarTower E F A] in
/-- The complex Lie algebra `ℂ ⊗_ℝ 𝔤₀` is spanned over `ℂ` by the vectors `1 ⊗ X`. -/
theorem span_one_tmul_eq_top :
    Submodule.span ℂ (Set.range fun X : D.realLieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] X) = ⊤ := by
  rw [_root_.eq_top_iff]
  rintro Y -
  refine TensorProduct.inductionOn (motive := fun Y => Y ∈ Submodule.span ℂ
    (Set.range fun X : D.realLieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] X)) Y (fun a X => ?_) (fun x y hx hy => Submodule.add_mem _ hx hy)
  have h : a ⊗ₜ[ℝ] X = a • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨X, rfl⟩)

/-- **Irreducible `(𝔤, K_∞)`-submodules.** The `K_∞`-finite vectors of a representation
unitary on `|ν| = 1` with a central character contain an irreducible admissible
`(𝔤, K_∞)`-module. -/
theorem harrisGKSubmodule : HarrisGKSubmoduleStatement.{u,v,w,h} D C := by
  intro P hP χ hχ
  have := RealRepresentation.nontrivial_finitePart D C P hP χ hχ
  -- every element of `K_∞` multiplies the inner product by a constant
  have hρ : ∀ k : K∞, ∃ c : ℂ, ∀ u w : P.finitePart.toSubmodule,
      ⟪P.compactAction k u, P.compactAction k w⟫_ℂ = c * ⟪u, w⟫_ℂ := fun k =>
    ⟨_, fun u w => by
      rw [Submodule.coe_inner, Submodule.coe_inner]
      exact RealRepresentation.inner_action_action P hP χ hχ (k : G) u w⟩
  -- the vectors `1 ⊗ X` are skew-adjoint up to scalars
  have hπ : ∀ Y ∈ Set.range fun X : D.realLieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] X, ∃ c : ℂ,
      ∀ u w : P.finitePart.toSubmodule, ⟪P.lie Y u, w⟫_ℂ + ⟪u, P.lie Y w⟫_ℂ = c * ⟪u, w⟫_ℂ := by
    rintro _ ⟨X, rfl⟩
    exact RealRepresentation.exists_inner_lie_add_inner_lie P hP χ hχ X
  -- a continuous matrix representation of `K_∞` with a nonzero intertwiner
  obtain ⟨v, hv⟩ := exists_ne (0 : P.finitePart.toSubmodule)
  let Wv := FiniteVectors.orbitSubrepresentation P.compactAction v
  have : Module.Finite ℂ Wv.toSubmodule := P.isGKModule.1 v
  let d := Module.finrank ℂ Wv.toSubmodule
  let b : Module.Basis (Fin d) ℂ Wv.toSubmodule := Module.finBasis ℂ _
  let R := Wv.toRepresentation
  let τ : K∞ →* Matrix (Fin d) (Fin d) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom.comp R
  let T : (Fin d → ℂ) →ₗ[ℂ] P.finitePart.toSubmodule :=
    Wv.toSubmodule.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hmul : ∀ (k : K∞) (y : Wv.toSubmodule), τ k *ᵥ b.equivFun y = b.equivFun (R k y) :=
    fun k y => by
      simp only [Module.Basis.equivFun_apply]
      exact LinearMap.toMatrix_mulVec_repr b b (R k) y
  have hT : T ∈ gkIntertwiners P.compactAction d τ := by
    intro k x
    obtain ⟨y, rfl⟩ : ∃ y, b.equivFun y = x := ⟨b.equivFun.symm x, b.equivFun.apply_symm_apply x⟩
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, hmul, LinearEquiv.symm_apply_apply]
    rfl
  have hT0 : T ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun h0 (b.equivFun ⟨v, FiniteVectors.self_mem_orbitSpan _ v⟩)
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Submodule.subtype_apply, LinearMap.zero_apply] at h1
    exact hv h1
  have hτc : Continuous τ := by
    have hR : ∀ j, Continuous fun k : K∞ => R k (b j) := fun j => by
      refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
      exact P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have heq : (fun k : K∞ => τ k i j) = fun k => b.coord i (R k (b j)) := funext fun k => by
      simp [τ, LinearMap.toMatrixAlgEquiv_apply]
    rw [heq]
    exact (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (hR j)
  have hadm := isAdmissibleGKModule_compactAction D C P d τ hτc
  have hne : gkIntertwiners P.compactAction d τ ≠ ⊥ := by
    intro h0
    rw [h0, Submodule.mem_bot] at hT
    exact hT0 hT
  -- an irreducible stable subspace
  obtain ⟨W, hW⟩ := exists_isIrreducible_of_quasiUnitary P.lie P.isGKModule.1 hρ _
    (span_one_tmul_eq_top D) hπ hadm hne
  refine ⟨W, inferInstance, inferInstance, PlaceComponent.restrictCompact hW.2.1,
    PlaceComponent.restrictLie hW.2.1,
    (D.archimedeanPair C).isGKModule_restrict P.isGKModule hW.2.1,
    PlaceComponent.isIrreducibleGKModule_restrict hW, ?_,
    W.subtype, Subtype.val_injective, fun k x => rfl, fun X x => rfl⟩
  exact IsAdmissibleGKModule.of_injective (isAdmissibleGKModule_compactAction D C P)
    { toLinearMap := W.subtype, isIntertwining' := fun k => LinearMap.ext fun x => rfl }
    Subtype.val_injective

end Langlands.Shimura.KottwitzReal
