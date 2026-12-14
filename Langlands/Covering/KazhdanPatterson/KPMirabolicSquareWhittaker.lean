import Langlands.Covering.KazhdanPatterson.KPColumnFunctionalBound
import Langlands.Covering.KazhdanPatterson.KPMirabolicRankStep

/-! # Whittaker functionals from square sums on the mirabolic group -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open MeasureTheory HarmonicAnalysis Filter GeneralLinear.Mirabolic
open Whittaker (entrywiseCharacter)
open Whittaker.UpperUnipotentCharacter (successorUnipotent radicalUnipotent
  exists_radical_mul_successor)
open Whittaker.TopDerivativeComparison (entrywiseCharacter_radical entrywiseCharacter_successor)
open scoped _root_.Topology Matrix

variable {F : Type} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {m : ℕ}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {V : Type} [AddCommGroup V] [Module ℂ V]

local instance : MeasurableSpace F := borel F
local instance : BorelSpace F := ⟨rfl⟩

omit [IsNonarchimedeanLocalField F] [ValuativeRel F] [IsTopologicalGroup E] in
private theorem whittaker_of_predecessor (C : Cover F (m+1) E) (ρ : Representation ℂ E V)
    (ψ : UnitaryAdditiveCharacter F) (L Λ : Module.Dual ℂ V)
    (hL : ∀ a v, L (ρ (C.shift a) v) = lastCharacter ψ m a * L v)
    (hw : IsWhittakerForm C.predecessor (ρ.comp C.predecessorSubgroup.subtype) ψ Λ)
    (hz : ∀ v, (∀ g : C.predecessorSubgroup, L (ρ g.val v) = 0) → Λ v = 0) :
    IsWhittakerForm C ρ ψ Λ := by
  have hcol (a : Fin (m+1) → F) (v : V) :
      Λ (ρ (C.shift a) v) = lastCharacter ψ m a * Λ v := by
    have he := hz (ρ (C.shift a) v - lastCharacter ψ m a • v) (by
      intro g
      rw [map_sub, map_smul, C.shift_action, map_sub, map_smul, hL,
        C.lastCharacter_predecessor, smul_eq_mul, sub_self])
    rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
  have hχ (a : Fin (m+1) → F) :
      (entrywiseCharacter ψ.complex (m+2) (radicalUnipotent m a) : ℂ) = lastCharacter ψ m a := by
    rw [radicalUnipotent, entrywiseCharacter_radical, Derivative.Mirabolic.theta_apply,
      radicalCoordinates_element]
    rfl
  intro u v
  obtain ⟨b,_,he⟩ := exists_radical_mul_successor m u
  have hb : Λ (ρ (C.lift (successorUnipotent m b)) v) =
      (entrywiseCharacter ψ.complex (m+1) b : ℂ) • Λ v := hw b v
  rw [he, map_mul, map_mul, Module.End.mul_apply, map_mul, Units.val_mul, hχ,
    entrywiseCharacter_successor, mul_smul, ← hb]
  exact hcol _ _

/-- A nonzero smooth dual vector with the square bound yields a nonzero
Whittaker form vanishing on vectors with identically zero coefficient. -/
def KPMirabolicSquareWhittakerStatement : Prop :=
  ∀ (F : Type) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (ψ : UnitaryAdditiveCharacter F) (m : ℕ)
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (C : Cover F m E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V),
    IsSmooth ρ → (∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ (ρ g v) = ℓ v) →
    HasUnitaryKernel C ρ → HasSquareBound C ρ ℓ → ℓ ≠ 0 →
    ∃ Λ : Module.Dual ℂ V, Λ ≠ 0 ∧ IsWhittakerForm C ρ ψ Λ ∧
      ∀ v, (∀ g, ℓ (ρ g v) = 0) → Λ v = 0

theorem kpMirabolicSquareWhittaker : KPMirabolicSquareWhittakerStatement := by
  intro F _ _ _ _ ψ m
  induction m with
  | zero =>
    intro E _ _ _ V _ _ C ρ ℓ _ _ _ _ hn
    refine ⟨ℓ,hn,?_,fun v hv => by simpa using hv 1⟩
    intro u v
    have hu : u = 1 := by
      let e := upperUnipotentEquiv (n := 0) (F := F)
      have h : e.symm u = 1 := Subsingleton.elim _ _
      simpa only [map_one, e.apply_symm_apply] using congrArg e h
    simp [hu]
  | succ m ih =>
    intro E _ _ _ V _ _ C ρ ℓ hρ hℓ hk hs hn
    have := GeneralLocalField.secondCountableTopology F
    let ν : AdditiveHaarMeasure F := ⟨Measure.addHaar, inferInstance, inferInstance⟩
    obtain ⟨L,hL,hχ,hf,hb,hz⟩ := kpColumnFunctionalBound F m E V C ρ ℓ ν ψ hρ hℓ hk hs hn
    let τ := ρ.comp C.predecessorSubgroup.subtype
    have hτ : IsSmooth τ := isSmooth_comp C.predecessorSubgroup.subtype continuous_subtype_val hρ
    have hk' : HasUnitaryKernel C.predecessor τ := by
      intro g hg
      apply hk g.val
      rw [← C.successor_predecessor_proj, hg, map_one]
    obtain ⟨Λ,hΛ,hw,hv⟩ := ih _ V C.predecessor τ L hτ hf hk' hb hL
    refine ⟨Λ,hΛ,whittaker_of_predecessor C ρ ψ L Λ hχ hw hv,?_⟩
    intro v h
    apply hv
    intro g
    apply hz
    intro b
    change ℓ (ρ b (ρ g.val v)) = 0
    rw [← Module.End.mul_apply, ← map_mul, h]

end Langlands.KazhdanPatterson.MirabolicRank
