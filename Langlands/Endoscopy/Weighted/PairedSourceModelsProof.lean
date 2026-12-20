import Langlands.Endoscopy.Weighted.PairedSourceModels
import Langlands.Endoscopy.Weighted.PairedMatchingProof

/-! # Transport of integral directions and choice of paired families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard RootInduction Langlands.Ngo.Nonstandard
open scoped TensorProduct

universe a x y b z t g u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

section Directions

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ}

private def ratDirection {X : Type*} [AddCommGroup X] (z : X →ₗ[ℤ] ℤ) :
    (ℚ ⊗[ℤ] X) →ₗ[ℚ] ℚ :=
  (((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap).comp z).liftBaseChange ℚ

private theorem ratDirection_apply {X : Type*} [AddCommGroup X] (z : X →ₗ[ℤ] ℤ) (x : X) :
    ratDirection z (ratMap X x) = (z x : ℚ) := by
  unfold ratDirection
  change (((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap).comp z).liftBaseChange ℚ
    ((1 : ℚ) ⊗ₜ[ℤ] x) = _
  rw [LinearMap.liftBaseChange_one_tmul]
  rfl

private theorem line_zero {X : Type*} [AddCommGroup X] [Module ℚ X]
    (z : X →ₗ[ℚ] ℚ) {x y : X} (h : ℚ ∙ x = ℚ ∙ y) : z x = 0 ↔ z y = 0 := by
  have test (u : X) : z u = 0 ↔ (ℚ ∙ u) ≤ LinearMap.ker z := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  rw [test, test, h]

private theorem rat_action {X : Type*} [AddCommGroup X] (a : X ≃ₗ[ℤ] X) (x : X) :
    ratMap X (a x) = a.baseChange ℤ ℚ _ _ (ratMap X x) := by
  change (1 : ℚ) ⊗ₜ[ℤ] a x = a.baseChange ℤ ℚ _ _ ((1 : ℚ) ⊗ₜ[ℤ] x)
  rw [LinearEquiv.baseChange_tmul]

/-- The rational isogeny transports both invariant directions after multiplying
its pullback by a positive integer. Membership in a geometric Levi depends
only on the root line, even when both signs occur. -/
theorem LeviDirections.paired (M : LeviPair ρ) (hd : LeviDirections ρ.first M.first) :
    LeviDirections ρ.second M.second := by
  obtain ⟨⟨z, hz, hcut⟩, y, hy, hreg⟩ := hd
  obtain ⟨f, _, hf, _⟩ := clearedCharacterMaps ψ
  have hn : firstIndex ψ * secondIndex ψ ≠ 0 := by
    intro hn
    have h := parameterModulus_pos ψ
    simp [parameterModulus, hn] at h
  have inv (v : A.X →ₗ[ℤ] ℤ) (hv : ∀ g x, v ((ρ.first g).weightEquiv x) = v x)
      (g : Γ) (x : B.X) : (v.comp f) ((ρ.second g).weightEquiv x) = v.comp f x := by
    have he : (ρ.first g).weightEquiv (f x) = f ((ρ.second g).weightEquiv x) := by
      apply characterRatMap_injective A
      rw [rat_action, hf, hf, map_nsmul, (ρ.compat g).2.2.1, rat_action]
    rw [LinearMap.comp_apply, ← he, hv, LinearMap.comp_apply]
  have test (v : A.X →ₗ[ℤ] ℤ) (i : A.I) (j : B.I)
      (he : ℚ ∙ ratMap A.X (A.datum.root i) = ℚ ∙ ψ.pull (ratMap B.X (B.datum.root j))) :
      v (A.datum.root i) = 0 ↔ (v.comp f) (B.datum.root j) = 0 := by
    have h₁ := line_zero (ratDirection v) he
    have h₂ := ratDirection_apply v (f (B.datum.root j))
    rw [hf, map_nsmul, nsmul_eq_mul] at h₂
    rw [ratDirection_apply, Int.cast_eq_zero] at h₁
    rw [h₁, LinearMap.comp_apply, ← Int.cast_eq_zero (α := ℚ), ← h₂,
      mul_eq_zero, Nat.cast_eq_zero, or_iff_right hn]
  have partner (j : B.I) (hj : j ∈ M.second) : ∃ i ∈ M.first,
      ℚ ∙ ratMap A.X (A.datum.root i) = ℚ ∙ ψ.pull (ratMap B.X (B.datum.root j)) := by
    have h : ℚ ∙ ψ.pull (ratMap B.X (B.datum.root j)) ∈ (fun x => ℚ ∙ x) '' A.roots M.first := by
      rw [← M.roots]
      exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨_, ⟨i, hi, rfl⟩, he⟩ := h
    exact ⟨i, hi, he⟩
  refine ⟨⟨z.comp f, inv z hz, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩,
    ⟨y.comp f, inv y hy, fun j hj => ?_⟩⟩
  · obtain ⟨i, hi, he⟩ := partner j hj
    exact (test z i j he).mp ((hcut i).mp hi)
  · have h : ℚ ∙ ψ.pull (ratMap B.X (B.datum.root j)) ∈ (fun x => ℚ ∙ x) '' A.roots Set.univ := by
      rw [← ψ.roots]
      exact ⟨_, ⟨j, Set.mem_univ _, rfl⟩, rfl⟩
    obtain ⟨_, ⟨i, _, rfl⟩, he⟩ := h
    have hi := (hcut i).mpr ((test z i j he).mpr hj)
    have hm : ℚ ∙ ψ.pull (ratMap B.X (B.datum.root j)) ∈
        (fun x => ℚ ∙ ψ.pull x) '' B.roots M.second := by
      rw [M.roots]
      exact ⟨_, ⟨i, hi, rfl⟩, he⟩
    obtain ⟨_, ⟨j', hj', rfl⟩, hline⟩ := hm
    obtain ⟨w, hw⟩ := M.levi₂.1
    have hv := line_zero ((ratDirection (B.datum.flip.toLinearMap w)).comp ψ.pull.symm.toLinearMap)
      hline
    simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, ratDirection_apply, Int.cast_eq_zero] at hv
    rw [hw] at hj' ⊢
    exact hv.mp hj'
  · obtain ⟨i, hi, he⟩ := partner j hj
    exact mt (test y i j he).mpr (hreg i hi)

end Directions

section Families

variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {σ : Γ →* D.datum.Aut}
  {S : Set D.I} {h : IsLevi D σ S}

omit [Finite Γ] in
theorem LeviDirections.chamber (hd : LeviDirections σ S) (h : IsLevi D σ S) :
    (trivial h).HasChamber := by
  obtain ⟨y, hy, hs⟩ := hd.2
  obtain ⟨v, hv⟩ := D.datum.flip.toPerfPair.surjective y
  subst y
  refine ⟨v, fun g => ?_, hs⟩
  apply D.datum.flip.toPerfPair.injective
  ext x
  change D.datum.toLinearMap x ((σ g).coweightEquiv v) = D.datum.toLinearMap x v
  rw [← RootPairing.Equiv.toLinearMap_weightEquiv]
  exact hy g x

theorem StableLieFamily.ModelInputs.exists_family {R : InducedDiagram (trivial h)}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {p : ℕ} [Fact p.Prime] [CharP F p]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (hm : StableLieFamily.ModelInputs R π e p)
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hd : LeviDirections σ S) :
    ∃ U : StableLieFamily h π e, U.A = R ∧ U.Unramified ∧ ∀ i, (U.Ui i).Standard := by
  choose Ci Ui hUi using fun i => (hm i).family
    (fun hdvd => hw (dvd_trans hdvd ((trivial h).weyl_dvd R i))) hg (R i).levi
    ((trivial h).directions R hd (hd.chamber h) i)
  exact ⟨⟨R, Ci, Ui⟩, rfl, fun i => ⟨(hUi i).integral, (hUi i).ambient, (hUi i).levi⟩,
    fun i => (hUi i).standard⟩

end Families

theorem pairedSourceModels.{a',x',y',b',z',t',g',u',w'}
    {A : BasedDatum.{a',x',y'}} {B : BasedDatum.{b',z',t'}}
    {ψ : Isogeny A B} {Γ : Type g'} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u'} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ) (p : ℕ) [Fact p.Prime] [CharP F p]
    {V : Type w'} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters A) (R : InducedDiagram (trivial M.levi₁))
    (S : InducedDiagram (trivial M.levi₂)) : PairedSourceModelsStatement M π p e R S := by
  intro hd
  have hd' := hd.paired M
  refine ⟨hd', fun hlt hR hS => ?_⟩
  obtain ⟨hp, hΓ⟩ := max_lt_iff.mp hlt
  have hg : ¬ p ∣ Nat.card Γ := fun h => hΓ.not_ge (Nat.le_of_dvd Nat.card_pos h)
  have hw := (pairedPrimeBound_conditions ψ (Fact.out : p.Prime) hp).2
  have hA : ¬ p ∣ Nat.card A.datum.weylGroup := fun h =>
    hw (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)
  have hB : ¬ p ∣ Nat.card B.datum.weylGroup := fun h =>
    hw (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
  obtain ⟨U, hu, hU, hU'⟩ := hR.exists_family hA hg hd
  obtain ⟨W, hw, hW, hW'⟩ := hS.exists_family hB hg hd'
  exact ⟨U, W, hu, hw, hU, hW, hU', hW'⟩

end Langlands.Endoscopy.Weighted
