import Langlands.Representation.Archimedean.RealSmoothGKRestriction
import Langlands.Representation.Archimedean.SmoothUnitsIntertwinerLie

/-! # Comparing the smooth closures of an algebraic submodule -/

noncomputable section

open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors Topology

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV uE uF

variable {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

local notation "I" => matrixModel ℝ n
local notation "G" => Langlands.GeneralLinear n ℝ
local notation "K" => Matrix.unitaryGroup (Fin n) ℝ
local notation:max "D" R:max => DerivativeSmoothVectors I R
local notation:max "ε" R:max => derivativeCLM I R []

variable (R : Langlands.GeneralLinear n ℝ →* (E →L[ℂ] E))
  (S : Langlands.GeneralLinear n ℝ →* (F →L[ℂ] F))

/-- An injective continuous smooth comparison restricts to the Banach realizations
of an embedded Harish-Chandra module on both sides. -/
def RealSmoothRestrictionComparisonStatement : Prop :=
  have := ‹CompleteSpace E›;
  have := ‹CompleteSpace F›;
  IsContinuousRepresentation R → IsContinuousRepresentation S →
    ∀ (ρ : Representation ℂ K V)
      (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V),
      IsRealGKModule n ρ π → IsAdmissibleGKModule ρ →
      ∀ (e : V →ₗ[ℂ] D R), Function.Injective e → IsSmoothGKIntertwiner ℝ n R ρ π e →
        ∀ (T : D R →L[ℂ] D S), Function.Injective T →
          (∀ g x, T (representation I R g x) = representation I S g (T x)) →
          let f := T.toLinearMap.comp e
          let U := ((ε R).toLinearMap.comp e).range.topologicalClosure
          let W := ((ε S).toLinearMap.comp f).range.topologicalClosure
          ∃ (hU : ∀ (g : G) x, x ∈ U → R g x ∈ U)
            (hW : ∀ (g : G) y, y ∈ W → S g y ∈ W),
            let R₀ := banachRestriction R U hU
            let S₀ := banachRestriction S W hW
            IsContinuousRepresentation R₀ ∧ IsContinuousRepresentation S₀ ∧
            ∃ (J : D R₀ →L[ℂ] D R) (J' : D S₀ →L[ℂ] D S) (A : D R₀ →L[ℂ] D S₀),
              IsClosedEmbedding J ∧ IsClosedEmbedding J' ∧
              J.toLinearMap.range = e.range.topologicalClosure ∧
              J'.toLinearMap.range = f.range.topologicalClosure ∧
              (smoothKFinite ℝ n R₀).map J.toLinearMap = e.range ∧
              (smoothKFinite ℝ n S₀).map J'.toLinearMap = f.range ∧
              (∀ g x, J (representation I R₀ g x) = representation I R g (J x)) ∧
              (∀ g y, J' (representation I S₀ g y) = representation I S g (J' y)) ∧
              (∀ x, J' (A x) = T (J x)) ∧ Function.Injective A ∧
              (∀ g x, A (representation I R₀ g x) = representation I S₀ g (A x)) ∧
              (∀ y ∈ smoothKFinite ℝ n S₀, ∃ x ∈ smoothKFinite ℝ n R₀, A x = y) ∧
              (Function.Surjective A → e.range.topologicalClosure.map T.toLinearMap = f.range.topologicalClosure)

set_option maxHeartbeats 800000 in
theorem realSmoothRestrictionComparison : RealSmoothRestrictionComparisonStatement (V := V) R S := by
  intro hR hS ρ π hGK hadm e he₀ he T hTi hTG f U W
  have hf : IsSmoothGKIntertwiner ℝ n S ρ π f := by
    refine ⟨fun k x => ?_, fun X x => ?_⟩
    · change T (e (ρ k x)) = representation I S (Unitary.toUnits k) (T (e x))
      rw [he.1, hTG]
    · change T (e (π (1 ⊗ₜ X) x)) = operator I S X (T (e x))
      rw [he.2]
      exact smoothUnitsIntertwinerLie (Matrix (Fin n) (Fin n) ℝ) E F R S hR hS T hTG X (e x)
  obtain ⟨hU, hR₀, J, hJ, hJR, hJK, hJG⟩ :=
    realSmoothGKRestriction n V ρ π E R e hGK hadm hR he₀ he
  obtain ⟨hW, hS₀, J', hJ', hJR', hJK', hJG'⟩ :=
    realSmoothGKRestriction n V ρ π F S f hGK hadm hS (hTi.comp he₀) hf
  let R₀ := banachRestriction R U hU
  let S₀ := banachRestriction S W hW
  have hsub : Set.range e ⊆ T ⁻¹' Set.range J' := by
    rintro _ ⟨z, rfl⟩
    change f z ∈ J'.toLinearMap.range
    rw [hJR']
    exact Submodule.le_topologicalClosure _ (f.mem_range_self z)
  have hmem (x : D R₀) : T (J x) ∈ J'.toLinearMap.range := by
    have hx : J x ∈ e.range.topologicalClosure := hJR ▸ J.toLinearMap.mem_range_self x
    exact closure_minimal hsub (hJ'.isClosed_range.preimage T.continuous) hx
  let q := LinearEquiv.ofInjective J'.toLinearMap hJ'.injective
  let A₀ := q.symm.toLinearMap.comp ((T.toLinearMap.comp J.toLinearMap).codRestrict J'.toLinearMap.range hmem)
  have hA₀ (x : D R₀) : J' (A₀ x) = T (J x) :=
    congrArg Subtype.val (q.apply_symm_apply ((T.toLinearMap.comp J.toLinearMap).codRestrict J'.toLinearMap.range hmem x))
  let A : D R₀ →L[ℂ] D S₀ := ⟨A₀, hJ'.isEmbedding.continuous_iff.mpr
    ((show (J' : D S₀ → D S) ∘ A₀ = T ∘ J from funext hA₀).symm ▸ T.continuous.comp J.continuous)⟩
  have hA (x : D R₀) : J' (A x) = T (J x) := hA₀ x
  have hAi : Function.Injective A := fun x y h => hJ.injective (hTi ((hA x).symm.trans ((congrArg J' h).trans (hA y))))
  have hAG (g : G) (x : D R₀) : A (representation I R₀ g x) = representation I S₀ g (A x) := by
    apply hJ'.injective
    rw [hA, hJG, hTG, hJG', hA]
  have hAK (y : D S₀) (hy : y ∈ smoothKFinite ℝ n S₀) : ∃ x ∈ smoothKFinite ℝ n R₀, A x = y := by
    have hy' : J' y ∈ f.range := hJK' ▸ Submodule.mem_map_of_mem hy
    obtain ⟨z, hz⟩ := hy'
    have hze : e z ∈ (smoothKFinite ℝ n R₀).map J.toLinearMap := hJK.symm ▸ e.mem_range_self z
    obtain ⟨x, hx, hxJ⟩ := hze
    refine ⟨x, hx, hJ'.injective ?_⟩
    rw [hA, show J x = e z from hxJ]
    exact hz
  refine ⟨hU, hW, hR₀, hS₀, J, J', A, hJ, hJ', hJR, hJR', hJK, hJK', hJG, hJG',
    hA, hAi, hAG, hAK, ?_⟩
  intro hs
  rw [← hJR, ← hJR']
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨A x, hA x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hs x
    exact ⟨J z, J.toLinearMap.mem_range_self z, (hA z).symm⟩

end Langlands.Archimedean
