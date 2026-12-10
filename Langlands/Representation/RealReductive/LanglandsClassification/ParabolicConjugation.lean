import Langlands.Representation.RealReductive.CentralizerRealReductiveProof
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.RealReductive.ProductExpChart

/-!
# Conjugation of parabolic induction data

Conjugation of the parabolic subgroups and split components transports the
positive root spaces, the half-sum of roots with multiplicities, and the
nilradical subgroups.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Filter Langlands.LinearLieGroup
open scoped Topology

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

private def ambientAdjoint (R : RealReductiveGroup 𝔸 G) (g : G) : 𝔸 ≃ₗ[ℝ] 𝔸 :=
  { R.ad g with
    invFun := R.ad g⁻¹
    left_inv := fun X => by
      change R.ad g⁻¹ (R.ad g X) = X
      rw [← R.ad_mul, inv_mul_cancel, R.ad_one]
    right_inv := fun X => by
      change R.ad g (R.ad g⁻¹ X) = X
      rw [← R.ad_mul, mul_inv_cancel, R.ad_one] }

private theorem ad_mem_lie (g : G) {X : 𝔸} (hX : X ∈ R.lieAlgebra) : R.ad g X ∈ R.lieAlgebra := by
  have h := (R.adjoint g ⟨X, hX⟩).property
  simpa only [R.coe_adjoint_apply, ← R.ad_apply] using h

private theorem ad_commutator (g : G) (X Y : 𝔸) :
    R.ad g (X * Y - Y * X) = R.ad g X * R.ad g Y - R.ad g Y * R.ad g X := by
  have he (Z : 𝔸) : R.ad g Z = unitConjugation (R.toUnits g) Z := R.ad_apply g Z
  simp only [he, map_sub, unitConjugation_mul]

variable {P P' : ParabolicPair R} {g : G}

/-- The adjoint action identifies the split components when it maps one onto the other. -/
def conjugateSplitEquiv (P : ParabolicPair R)
    (h : P.splitPart.map (R.ad g) = P'.splitPart) :
    P.splitPart ≃ₗ[ℝ] P'.splitPart :=
  (ambientAdjoint R g).ofSubmodules _ _ h

@[simp]
theorem coe_conjugateSplitEquiv (h : P.splitPart.map (R.ad g) = P'.splitPart)
    (H : P.splitPart) : (conjugateSplitEquiv P h H : 𝔸) = R.ad g H :=
  rfl

private theorem conjugateSplitEquiv_inv (h : P.splitPart.map (R.ad g) = P'.splitPart) :
    P'.splitPart.map (R.ad g⁻¹) = P.splitPart := by
  rw [← h, ← Submodule.map_comp]
  have hc : (R.ad g⁻¹).comp (R.ad g) = LinearMap.id := LinearMap.ext
    (ambientAdjoint R g).left_inv
  rw [hc, Submodule.map_id]

private theorem conjugateSplitEquiv_symm (h : P.splitPart.map (R.ad g) = P'.splitPart) :
    conjugateSplitEquiv P' (conjugateSplitEquiv_inv h) = (conjugateSplitEquiv P h).symm := by
  ext H
  rfl

private theorem ad_mem_rootSpace (h : P.splitPart.map (R.ad g) = P'.splitPart)
    {α : Module.Dual ℝ P.splitPart} {X : 𝔸} (hX : X ∈ P.rootSpace α) :
    R.ad g X ∈ P'.rootSpace ((conjugateSplitEquiv P h).symm.dualMap α) := by
  obtain ⟨hLie, hroot⟩ := P.mem_rootSpace.mp hX
  refine P'.mem_rootSpace.mpr ⟨ad_mem_lie g hLie, fun H' => ?_⟩
  obtain ⟨H, rfl⟩ := (conjugateSplitEquiv P h).surjective H'
  rw [coe_conjugateSplitEquiv, ← ad_commutator, hroot, map_smul]
  simp

private theorem map_rootSpace (h : P.splitPart.map (R.ad g) = P'.splitPart)
    (α : Module.Dual ℝ P.splitPart) :
    (P.rootSpace α).map (R.ad g) = P'.rootSpace ((conjugateSplitEquiv P h).symm.dualMap α) := by
  refine le_antisymm (by rintro _ ⟨X, hX, rfl⟩; exact ad_mem_rootSpace h hX) ?_
  intro Y hY
  have hy := ad_mem_rootSpace (conjugateSplitEquiv_inv h) hY
  rw [conjugateSplitEquiv_symm h] at hy
  refine ⟨R.ad g⁻¹ Y, ?_, (ambientAdjoint R g).right_inv Y⟩
  change R.ad g⁻¹ Y ∈ P.rootSpace α
  simpa only [LinearEquiv.symm_symm, ← LinearEquiv.dualMap_symm, LinearEquiv.apply_symm_apply] using hy

private theorem nonzero_rootSpace_mem_positive {α : Module.Dual ℝ P.splitPart}
    (hα : α ≠ 0) {X : 𝔸} (hX : X ∈ P.rootSpace α) (hX0 : X ≠ 0)
    (hpar : X ∈ P.parabolicSubalgebra) : α ∈ P.positiveRoots := by
  by_contra hn
  let S := ⨆ (β) (_ : β ≠ α), P.rootSpace β
  have hd : Disjoint (P.rootSpace α) S := P.iSupIndep_rootSpace α
  have hle : P.parabolicSubalgebra ≤ S :=
    sup_le (le_iSup₂ (f := fun β (_ : β ≠ α) => P.rootSpace β) 0 (Ne.symm hα))
      (iSup₂_le fun β hβ => le_iSup₂ (f := fun β (_ : β ≠ α) => P.rootSpace β)
        β (ne_of_mem_of_not_mem hβ hn))
  exact hX0 (Submodule.disjoint_def.mp hd X hX (hle hpar))

private theorem splitPart_le_parabolicSubalgebra (P : ParabolicPair R) :
    P.splitPart ≤ P.parabolicSubalgebra := by
  intro X hX
  refine (le_sup_left : P.rootSpace 0 ≤ P.parabolicSubalgebra) (P.mem_rootSpace.mpr ⟨
    P.splitPart_le hX, fun H => ?_⟩)
  rw [P.commute _ H.2 _ hX, sub_self, LinearMap.zero_apply, zero_smul]

private theorem commutator_mem_parabolicSubalgebra (P : ParabolicPair R) (X : R.lieAlgebra) {H : 𝔸}
    (hH : H ∈ P.parabolicSubalgebra) (hX : ∀ t : ℝ, R.exp (t • X) ∈ P.parabolicSubgroup) :
    (X : 𝔸) * H - H * X ∈ P.parabolicSubalgebra := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let c : ℝ → 𝔸 := fun t => NormedSpace.exp (t • (X : 𝔸)) * H *
    NormedSpace.exp (t • (-(X : 𝔸)))
  have hc (t : ℝ) : c t ∈ P.parabolicSubalgebra := by
    have ht := Submodule.mem_map_of_mem (f := R.ad (R.exp (t • X))) hH
    rw [P.mem_parabolicSubgroup.mp (hX t)] at ht
    rw [R.ad_apply, ← map_inv, ← R.exp_neg, R.coe_toUnits_exp, R.coe_toUnits_exp] at ht
    change NormedSpace.exp (t • (X : 𝔸)) * H * NormedSpace.exp (-(t • (X : 𝔸))) ∈
      P.parabolicSubalgebra at ht
    simpa only [c, smul_neg] using ht
  have hd : HasDerivAt c ((X : 𝔸) * H - H * X) 0 := by
    have h₁ := hasDerivAt_exp_smul_const (𝕂 := ℝ) (X : 𝔸) 0
    have h₂ := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(X : 𝔸)) 0
    have h₃ := (h₁.mul_const H).mul h₂
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h₃
    convert h₃ using 1
    noncomm_ring
  exact P.parabolicSubalgebra.closed_of_finiteDimensional.mem_of_tendsto
    hd.tendsto_slope_zero (Eventually.of_forall fun t => P.parabolicSubalgebra.smul_mem _
      (P.parabolicSubalgebra.sub_mem (hc (0 + t)) (hc 0)))

private theorem mem_positiveRoots_conjugate
    (hp : P'.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj g).toMonoidHom)
    (h : P.splitPart.map (R.ad g) = P'.splitPart)
    {α : Module.Dual ℝ P.splitPart} (hα : α ∈ P.positiveRoots) :
    (conjugateSplitEquiv P h).symm.dualMap α ∈ P'.positiveRoots := by
  let β := (conjugateSplitEquiv P h).symm.dualMap α
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
  have hXn : X ∈ P.nilradical := (le_iSup₂ (f := fun α (_ : α ∈ P.positiveRoots) => P.rootSpace α)
    α hα) hX
  let X₀ : R.lieAlgebra := ⟨X, (P.mem_rootSpace.mp hX).1⟩
  let Y := R.adjoint g X₀
  have hYeq : (Y : 𝔸) = R.ad g X := (R.coe_adjoint_apply g X₀).trans (R.ad_apply g X).symm
  have hY : (Y : 𝔸) ∈ P'.rootSpace β := by rw [hYeq]; exact ad_mem_rootSpace h hX
  have hY0 : (Y : 𝔸) ≠ 0 := by
    rw [hYeq]
    exact (ambientAdjoint R g).map_ne_zero_iff.mpr hX0
  have hβ : β ≠ 0 := ((conjugateSplitEquiv P h).symm.dualMap).map_ne_zero_iff.mpr hα.1.1
  have hnp : P.nilradicalSubgroup ≤ P.parabolicSubgroup :=
    le_sup_right.trans (centralizerRealReductive 𝔸 G R P).2.2.2.2.2.1
  have hYexp (t : ℝ) : R.exp (t • Y) ∈ P'.parabolicSubgroup := by
    rw [hp, ← map_smul, R.exp_adjoint_eq]
    exact Subgroup.mem_map.mpr ⟨R.exp (t • X₀),
      hnp (P.exp_mem_nilradicalSubgroup (P.nilradical.smul_mem t hXn)), rfl⟩
  have hαpos : 0 < α P.regularElement := hα.2
  let H' := conjugateSplitEquiv P h P.regularElement
  have hc := P'.commutator_mem_parabolicSubalgebra Y
    (P'.splitPart_le_parabolicSubalgebra H'.2) hYexp
  have he := (P'.mem_rootSpace.mp hY).2 H'
  have hval : β H' = α P.regularElement := by simp [β, H']
  have hz : (-(α P.regularElement)) • (Y : 𝔸) ∈ P'.parabolicSubalgebra := by
    rw [neg_smul, ← hval, ← he, neg_sub]
    exact hc
  have hYpar := P'.parabolicSubalgebra.smul_mem (-(α P.regularElement))⁻¹ hz
  rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hαpos.ne'), one_smul] at hYpar
  exact nonzero_rootSpace_mem_positive hβ hY hY0 hYpar

private theorem parabolicSubgroup_map_inv
    (hp : P'.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj g).toMonoidHom) :
    P.parabolicSubgroup = P'.parabolicSubgroup.map (MulAut.conj g⁻¹).toMonoidHom := by
  rw [hp, Subgroup.map_map]
  have hc : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
      MonoidHom.id G := MonoidHom.ext fun x => by
    simp [MulAut.conj_apply, mul_assoc]
  rw [hc, Subgroup.map_id]

private theorem positiveRoots_conjugate_iff
    (hp : P'.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj g).toMonoidHom)
    (h : P.splitPart.map (R.ad g) = P'.splitPart) (α : Module.Dual ℝ P.splitPart) :
    (conjugateSplitEquiv P h).symm.dualMap α ∈ P'.positiveRoots ↔ α ∈ P.positiveRoots := by
  refine ⟨fun hα => ?_, mem_positiveRoots_conjugate hp h⟩
  have hb := mem_positiveRoots_conjugate (parabolicSubgroup_map_inv hp)
    (conjugateSplitEquiv_inv h) hα
  rw [conjugateSplitEquiv_symm h] at hb
  simpa only [LinearEquiv.symm_symm, ← LinearEquiv.dualMap_symm, LinearEquiv.apply_symm_apply] using hb

private theorem map_nilradical
    (hp : P'.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj g).toMonoidHom)
    (h : P.splitPart.map (R.ad g) = P'.splitPart) :
    P.nilradical.map (R.ad g) = P'.nilradical := by
  let e := (conjugateSplitEquiv P h).symm.dualMap
  rw [nilradical, Submodule.map_iSup]
  simp only [Submodule.map_iSup, map_rootSpace h]
  refine le_antisymm (iSup₂_le fun α hα => ?_) (iSup₂_le fun β hβ => ?_)
  · exact le_iSup₂ (f := fun β (_ : β ∈ P'.positiveRoots) => P'.rootSpace β)
      (e α) ((positiveRoots_conjugate_iff hp h α).mpr hα)
  · obtain ⟨α, rfl⟩ := e.surjective β
    exact le_iSup₂ (f := fun α (_ : α ∈ P.positiveRoots) => P'.rootSpace (e α))
      α ((positiveRoots_conjugate_iff hp h α).mp hβ)

private theorem map_nilradicalSubgroup
    (hp : P'.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj g).toMonoidHom)
    (h : P.splitPart.map (R.ad g) = P'.splitPart) :
    P.nilradicalSubgroup.map (MulAut.conj g).toMonoidHom = P'.nilradicalSubgroup := by
  rw [nilradicalSubgroup, nilradicalSubgroup, MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨R.adjoint g X, ?_, R.exp_adjoint_eq g X⟩
    rw [R.coe_adjoint_apply, ← R.ad_apply, ← map_nilradical hp h]
    exact Submodule.mem_map_of_mem hX
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨X, rfl⟩ := (R.adjoint g).surjective Y
    refine ⟨R.exp X, ⟨X, ?_, rfl⟩, (R.exp_adjoint_eq g X).symm⟩
    rw [R.coe_adjoint_apply, ← R.ad_apply, ← map_nilradical hp h] at hY
    obtain ⟨Z, hZ, he⟩ := hY
    exact (ambientAdjoint R g).injective he ▸ hZ

private theorem rho_conjugate
    (hp : P'.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj g).toMonoidHom)
    (h : P.splitPart.map (R.ad g) = P'.splitPart) (H : P.splitPart) :
    P'.rho (conjugateSplitEquiv P h H) = P.rho H := by
  classical
  let e := (conjugateSplitEquiv P h).symm.dualMap
  rw [P'.rho_apply, P.rho_apply, mul_right_inj' (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  symm
  apply Finset.sum_bij (fun α _ => e α)
  · intro α hα
    simpa only [Set.Finite.mem_toFinset, e] using
      (positiveRoots_conjugate_iff hp h α).mpr (P.positiveRoots_finite.mem_toFinset.mp hα)
  · exact fun α _ β _ hab => e.injective hab
  · intro β hβ
    obtain ⟨α, rfl⟩ := e.surjective β
    refine ⟨α, P.positiveRoots_finite.mem_toFinset.mpr ((positiveRoots_conjugate_iff hp h α).mp
      (P'.positiveRoots_finite.mem_toFinset.mp hβ)), rfl⟩
  · intro α _
    have he := ((ambientAdjoint R g).ofSubmodules _ _ (map_rootSpace h α)).finrank_eq
    rw [he]
    simp [e]

end ParabolicPair

/-- Conjugate parabolic subgroups and split components have conjugate
nilradical subgroups and matching normalization exponents. -/
def ParabolicConjugationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P P' : ParabolicPair R) (g : G),
    P'.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj g).toMonoidHom →
    (∀ h : P.splitPart.map (R.ad g) = P'.splitPart,
      P.nilradicalSubgroup.map (MulAut.conj g).toMonoidHom = P'.nilradicalSubgroup ∧
      ∀ H : P.splitPart, P'.rho (ParabolicPair.conjugateSplitEquiv P h H) = P.rho H)

theorem parabolicConjugation : ParabolicConjugationStatement R := by
  intro P P' g hp h
  exact ⟨ParabolicPair.map_nilradicalSubgroup hp h, ParabolicPair.rho_conjugate hp h⟩

end Langlands.RealReductive
