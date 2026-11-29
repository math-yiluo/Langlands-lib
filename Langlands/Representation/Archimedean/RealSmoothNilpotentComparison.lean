import Langlands.Representation.Archimedean.RealSmoothComparisonFiniteLength
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Smooth comparison through a nilpotent invariant filtration -/

noncomputable section

open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV uE uF

variable {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]

local notation "O" => Matrix.unitaryGroup (Fin n) ℝ
local notation "L" => ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ

variable {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}

private abbrev subRep (W : Submodule ℂ V) (hW : ∀ k v, v ∈ W → ρ k v ∈ W) : Representation ℂ O W :=
  (⟨W, hW⟩ : Subrepresentation ρ).toRepresentation

private theorem stable_range {U : Type uV} [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ O U} {ψ : L →ₗ⁅ℂ⁆ Module.End ℂ U}
    (f : V →ₗ[ℂ] U) (hK : ∀ k v, f (ρ k v) = σ k (f v)) (hL : ∀ X v, f (π X v) = ψ X (f v)) :
    IsGKSubmodule σ ψ f.range := by
  rw [← Submodule.map_top]
  exact isGKSubmodule_map_of_intertwine hK hL
    ⟨fun _ _ _ => Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩

private theorem finite_of_kernel_of_finite_target
    {P Q : Type uV} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (f : P →ₗ[ℂ] Q) [Module.Finite ℂ f.ker] [Module.Finite ℂ Q] : Module.Finite ℂ P := by
  let q := f.ker.liftQ f le_rfl
  have hqi : Function.Injective q := LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have : Module.Finite ℂ (P ⧸ f.ker) := FiniteDimensional.of_injective q hqi
  exact Module.Finite.of_submodule_quotient f.ker

set_option maxHeartbeats 500000 in
private theorem admissible_of_ker_of_range
    {U : Type uV} [AddCommGroup U] [Module ℂ U] {σ : Representation ℂ O U}
    (f : V →ₗ[ℂ] U) (hK : ∀ k v, f (ρ k v) = σ k (f v))
    (hk : ∀ k v, v ∈ f.ker → ρ k v ∈ f.ker)
    (hr : ∀ k u, u ∈ f.range → σ k u ∈ f.range)
    (ha : IsAdmissibleGKModule (subRep f.ker hk)) (hb : IsAdmissibleGKModule (subRep f.range hr)) :
    IsAdmissibleGKModule ρ := by
  intro d τ hτ
  have : Module.Finite ℂ (gkIntertwiners (subRep f.ker hk) d τ) := ha d τ hτ
  have : Module.Finite ℂ (gkIntertwiners (subRep f.range hr) d τ) := hb d τ hτ
  let F : gkIntertwiners ρ d τ →ₗ[ℂ] gkIntertwiners (subRep f.range hr) d τ := {
    toFun := fun t => ⟨f.rangeRestrict.comp t.val, fun k x => Subtype.ext ((congrArg f (t.property k x)).trans (hK k _))⟩
    map_add' := fun a b => Subtype.ext (LinearMap.comp_add _ _ _)
    map_smul' := fun c a => Subtype.ext (LinearMap.comp_smul _ _ _) }
  have hF (t : F.ker) (x : Fin d → ℂ) : t.val.val x ∈ f.ker := by
    have ht := LinearMap.mem_ker.mp t.property
    exact congrArg (fun p : gkIntertwiners (subRep f.range hr) d τ => (p.val x).val) ht
  let J : F.ker →ₗ[ℂ] gkIntertwiners (subRep f.ker hk) d τ := {
    toFun := fun t => ⟨t.val.val.codRestrict f.ker (hF t), fun k x => Subtype.ext (t.val.property k x)⟩
    map_add' := fun a b => Subtype.ext (LinearMap.ext fun _ => Subtype.ext rfl)
    map_smul' := fun c a => Subtype.ext (LinearMap.ext fun _ => Subtype.ext rfl) }
  have hJi : Function.Injective J := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact LinearMap.ext fun x =>
      congrArg (fun p : gkIntertwiners (subRep f.ker hk) d τ => (p.val x).val) hab
  have : Module.Finite ℂ F.ker := FiniteDimensional.of_injective
    (V := ↥F.ker) (V₂ := ↥(gkIntertwiners (subRep f.ker hk) d τ)) J hJi
  exact finite_of_kernel_of_finite_target (P := ↥(gkIntertwiners ρ d τ))
    (Q := ↥(gkIntertwiners (subRep f.range hr) d τ)) F

/-- Comparing the algebraic range of an intertwiner gives comparison for the
isomorphic quotient by its kernel. -/
theorem realSmoothComparison_quotKer_of_range
    {U : Type uV} [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ O U} {ψ : L →ₗ⁅ℂ⁆ Module.End ℂ U}
    (f : V →ₗ[ℂ] U) (hK : ∀ k v, f (ρ k v) = σ k (f v)) (hL : ∀ X v, f (π X v) = ψ X (f v))
    (h : let hR := stable_range f hK hL
      RealSmoothComparison.{uV, uE, uF} (subRep f.range hR.1) (BGChase.restrictLie ψ f.range hR.2)) :
    let hF := isGKSubmodule_ker_of_intertwine hK hL
    RealSmoothComparison.{uV, uE, uF} (ρ.quotient f.ker hF.1) (RealLeviDuality.quotLie π f.ker hF.2) := by
  intro hF
  let hR := stable_range f hK hL
  let e := f.quotKerEquivRange
  have hk (k : O) (x : V ⧸ f.ker) : e (ρ.quotient f.ker hF.1 k x) = subRep f.range hR.1 k (e x) := by
    obtain ⟨v, rfl⟩ := f.ker.mkQ_surjective x
    exact Subtype.ext (hK k v)
  have hl (X : Matrix (Fin n) (Fin n) ℝ) (x : V ⧸ f.ker) :
      e (RealLeviDuality.quotLie π f.ker hF.2 (1 ⊗ₜ X) x) =
        BGChase.restrictLie ψ f.range hR.2 (1 ⊗ₜ X) (e x) := by
    obtain ⟨v, rfl⟩ := f.ker.mkQ_surjective x
    exact Subtype.ext (hL (1 ⊗ₜ X) v)
  exact realSmoothComparison_of_equiv e.symm
    (fun k x => by apply e.injective; rw [e.apply_symm_apply, hk, e.apply_symm_apply])
    (fun X x => by apply e.injective; rw [e.apply_symm_apply, hl, e.apply_symm_apply]) h

/-- If all stable submodules of the kernel of a nilpotent intertwiner are
admissible and have smooth comparison, the same holds for every stable
submodule of the original real Harish-Chandra module. -/
def RealSmoothNilpotentComparisonStatement : Prop :=
  IsRealGKModule n ρ π →
    ∀ (s : Module.End ℂ V), (∀ k v, s (ρ k v) = ρ k (s v)) → (∀ X v, s (π X v) = π X (s v)) →
      IsNilpotent s →
      (∀ (W : Submodule ℂ V) (hW : IsGKSubmodule ρ π W), W ≤ s.ker →
        IsAdmissibleGKModule (subRep W hW.1) ∧
          RealSmoothComparison.{uV, uE, uF} (subRep W hW.1) (BGChase.restrictLie π W hW.2)) →
      ∀ (W : Submodule ℂ V) (hW : IsGKSubmodule ρ π W),
        IsAdmissibleGKModule (subRep W hW.1) ∧
          RealSmoothComparison.{uV, uE, uF} (subRep W hW.1) (BGChase.restrictLie π W hW.2)

set_option maxHeartbeats 1600000 in
theorem realSmoothNilpotentComparison : RealSmoothNilpotentComparisonStatement.{uV, uE, uF} (ρ := ρ) (π := π) := by
  intro hGK s hK hL ⟨m, hm⟩ hBase
  have hsker := isGKSubmodule_ker_of_intertwine hK hL
  have prove (j : ℕ) (W : Submodule ℂ V) (hW : IsGKSubmodule ρ π W)
      (hj : ∀ v ∈ W, (s ^ j) v = 0) :
      IsAdmissibleGKModule (subRep W hW.1) ∧
        RealSmoothComparison.{uV, uE, uF} (subRep W hW.1) (BGChase.restrictLie π W hW.2) := by
    induction j generalizing W with
    | zero =>
      apply hBase W hW
      intro v hv
      have hz : v = 0 := by simpa using hj v hv
      rw [hz]
      exact s.ker.zero_mem
    | succ j ih =>
      let σ := subRep W hW.1
      let ψ := BGChase.restrictLie π W hW.2
      let f := s.comp W.subtype
      have hk (k : O) (w : W) : f (σ k w) = ρ k (f w) := hK k w
      have hl (X : L) (w : W) : f (ψ X w) = π X (f w) := hL X w
      let hF := isGKSubmodule_ker_of_intertwine hk hl
      let hR := stable_range f hk hl
      let Z := s.ker ⊓ W
      have hZ : IsGKSubmodule ρ π Z :=
        ⟨fun k z hz => ⟨hsker.1 k z hz.1, hW.1 k z hz.2⟩, fun X z hz => ⟨hsker.2 X z hz.1, hW.2 X z hz.2⟩⟩
      let e : f.ker ≃ₗ[ℂ] Z := {
        toFun := fun z => ⟨z.val.val, z.property, z.val.property⟩
        invFun := fun z => ⟨⟨z.val, z.property.2⟩, z.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      obtain ⟨haZ, hcZ⟩ := hBase Z hZ inf_le_left
      have haK : IsAdmissibleGKModule (subRep f.ker hF.1) := haZ.of_injective
        (e.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl) e.injective
      have hcK : RealSmoothComparison.{uV, uE, uF} (subRep f.ker hF.1) (BGChase.restrictLie ψ f.ker hF.2) :=
        realSmoothComparison_of_equiv e.symm (fun _ _ => rfl) (fun _ _ => rfl) hcZ
      obtain ⟨haR, hcR⟩ := ih f.range hR (by
        rintro _ ⟨w, rfl⟩
        have hw := hj w.val w.property
        rw [pow_succ, Module.End.mul_apply] at hw
        exact hw)
      have haW : IsAdmissibleGKModule σ := admissible_of_ker_of_range f hk hF.1 hR.1 haK haR
      have hGKW : IsRealGKModule n σ ψ := hGK.of_injective
        (W.subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl) Subtype.val_injective (fun _ _ => rfl)
      exact ⟨haW, realSmoothComparisonExtension hGKW haW f.ker hF hcK
        (realSmoothComparison_quotKer_of_range f hk hl hcR)⟩
  exact fun W hW => prove m W hW fun v _ => by rw [hm, LinearMap.zero_apply]

end Langlands.Archimedean
