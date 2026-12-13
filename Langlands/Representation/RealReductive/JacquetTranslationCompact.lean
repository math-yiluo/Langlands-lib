import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialGeneration
import Langlands.Representation.Archimedean.HarishChandraPairOneParameter
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw
import Langlands.Representation.RealReductive.CompactCartanWeylSubgroup
import Langlands.Representation.RealReductive.EulerPoincareOrbitalReductionProof
import Langlands.Representation.RealReductive.CyclicCompactCartanWeights
import Langlands.Representation.RealReductive.CompactCartanWeightBasis
import Langlands.Algebra.HarishChandra.HighestWeightParameterCharacter
import Langlands.Algebra.HarishChandra.RegularReflectionOrbit
import Langlands.Representation.RealReductive.CompactCartanShiftSpectrum
import Langlands.Representation.RealReductive.CompactCartanRootOperators
import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter
import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.JacquetWeightTranslationStatement

/-! # The extremal finite-dimensional shift at a regular compact parameter -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.JacquetTranslation

open Langlands.Algebra.HarishChandra Langlands.LinearAlgebra.FiniteHyperplaneSegment
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Weyl

open ReflectionRoot
open private pull reflection_eq_of_wall eval_reflection from
  Langlands.Algebra.HarishChandra.RegularReflectionOrbit

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} (hC : IsSplitCartan H) (D : H) (Λ : H →ₗ[ℂ] ℂ)
  (hreal : ∀ a : ReflectionRoot H, (a.root D).im = 0)
  (hsign : ∀ a : ReflectionRoot H, 0 < (Λ a.coroot).re * (a.root D).re)

local notation "W" => rootReflectionGroup H
local notation "V" => H →ₗ[ℂ] ℂ

include hC hreal hsign in
private theorem eq_one_of_maximum (s : W) (hs : ∀ w : W, (w.val Λ D).re ≤ (s.val Λ D).re) :
    s = 1 := by
  have hint (a b : ReflectionRoot H) : (a.root b.coroot).im = 0 := by
    obtain ⟨k,hk⟩ := a.exists_int b hC
    rw [hk, Complex.intCast_im]
  let : Finite (ReflectionRoot H) := ReflectionRoot.finite hC
  let : MulAction W (H →ₗ[ℂ] ℂ) :=
    { smul := fun w x => w.val x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have ha : ReflectionArrangement (wall (H := H)) reflection := by
    refine ⟨reflection_mul_self, ?_, ?_, fun i j => reflection_eq_of_wall i j hC, ?_⟩
    · intro a x
      change (a.reflection.val x a.coroot).re = -(x a.coroot).re
      rw [eval_reflection, Complex.neg_re]
    · intro a b x h
      change (x a.coroot).re = 0 at h
      change (a.reflection.val x b.coroot).re = (x b.coroot).re
      rw [reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, h, hint, zero_mul, mul_zero, sub_zero, sub_zero]
    · intro w a
      obtain ⟨b,hb,he⟩ := pull a hC w
      exact ⟨b, fun x => congrArg Complex.re (hb x), he⟩
  have hreg (a : ReflectionRoot H) : (Λ a.coroot).re ≠ 0 :=
    left_ne_zero_of_mul (hsign a).ne'
  refine ha.eq_one_of_sameChamber (x := Λ) hreg (by rw [closure_range]; exact Subgroup.mem_top _) ?_
  intro a
  change 0 < (Λ a.coroot).re * (s.val Λ a.coroot).re
  have he := hs (a.reflection * s)
  change (a.reflection.val (s.val Λ) D).re ≤ _ at he
  rw [reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Complex.sub_re,
    Complex.mul_re, hreal, mul_zero, sub_zero, sub_le_self_iff] at he
  obtain ⟨b, hb, _⟩ := pull a hC s
  have hn : (s.val Λ a.coroot).re ≠ 0 := by rw [hb]; exact hreg b
  have hp := hsign a
  rcases mul_pos_iff.mp hp with ⟨ha, he'⟩ | ⟨ha, he'⟩
  · exact mul_pos ha ((nonneg_of_mul_nonneg_left he he').lt_of_ne hn.symm)
  · exact mul_pos_of_neg_of_neg ha ((nonpos_of_mul_nonneg_left he he').lt_of_ne hn)

include hC hreal hsign in
/-- A strictly dominant parameter has a unique maximizing Weyl element. -/
theorem dominant_max (s : W) (hs : (Λ D).re ≤ (s.val Λ D).re) : s = 1 := by
  classical
  let : Finite W := hC.finite_rootReflectionGroup
  let := Fintype.ofFinite W
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ (fun w : W => (w.val Λ D).re)
    Finset.univ_nonempty
  have he := eq_one_of_maximum hC D Λ hreal hsign w (fun v => hw v (Finset.mem_univ _))
  subst w
  exact eq_one_of_maximum hC D Λ hreal hsign s fun v => (hw v (Finset.mem_univ _)).trans hs

include hreal hsign in
theorem isolated_shift {F I : Type*} [AddCommGroup F] [Module ℂ F] [Fintype I]
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ F} (b : Module.Basis I ℂ F) (η : I → V)
    (hb : ∀ i (h : H), d h (b i) = η i h • b i) (M : V)
    (hmax : ∀ i, (η i D).re ≤ (M D).re) (i : I)
    (he : highestWeightParameterCharacter hC (Λ + η i) =
      highestWeightParameterCharacter hC (Λ + M)) : η i = M := by
  obtain ⟨s, hs⟩ := (highestWeightParameterCharacter_eq_iff hC _ _).mp he
  obtain ⟨p, hp⟩ := exists_perm_weightBasis b η hb hC s
  rw [map_add, ← hp] at hs
  have h := LinearMap.congr_fun hs D
  rw [LinearMap.add_apply, LinearMap.add_apply] at h
  have hr := congrArg Complex.re h
  rw [Complex.add_re, Complex.add_re] at hr
  have heq := dominant_max hC D Λ hreal hsign s (by linarith [hmax (p i)])
  subst s
  exact (hp i).symm.trans (add_left_cancel hs)

end Weyl

open RealReductiveGroup LieModule
open private isRealRegular_of_sortedWeightBasis from
  Langlands.Representation.RealReductive.CompactCartanShiftSpectrum
open private lie_eq_complexCartanForm from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
open private rootPairing_self_pos from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "L" => R.complexLieAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "W" => 𝔱 →ₗ[ℝ] ℂ

theorem compact_regular (ht : R.IsCompactCartan 𝔱) (X₀ : 𝔱) (hX : R.IsRegularElement 𝔱 X₀) :
    IsRealRegular H (-Complex.I • R.complexCartanOne X₀) := by
  obtain ⟨S, -⟩ := R.exists_sortedWeightBasis ht X₀ hX
  exact isRealRegular_of_sortedWeightBasis R S

private theorem compact_root (ht : R.IsCompactCartan 𝔱) (X₀ : 𝔱) (hX : R.IsRegularElement 𝔱 X₀)
    (a : ReflectionRoot H) : ∃ α : W, R.IsRoot 𝔱 α ∧ a.root = R.complexCartanForm α ∧
      a.coroot = R.compactCartanCorootElement α := by
  obtain ⟨S, β, hw, hb, -⟩ := R.exists_sortedWeightBasis ht X₀ hX
  obtain ⟨x, hx, hx₀⟩ := exists_ne_zero_of_weightSpace_ne_bot a.weightSpace_ne_bot
  have hre : S.b.repr x ≠ 0 := by simpa using hx₀
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hre
  have he := weight_eq_of_basis_repr_ne_zero S.b S.w S.mem hx (Finsupp.mem_support_iff.mp hi)
  let α := β i
  have hroot : a.root = R.complexCartanForm α := LinearMap.ext fun Y =>
    congrFun (he.symm.trans (hw i)) Y
  have hα : R.IsRoot 𝔱 α := by
    constructor
    · intro hz
      apply a.root_ne_zero
      rw [hroot, hz]
      exact map_zero (R.complexCartanLinearExtension (𝔱 := 𝔱))
    · intro hz
      have hm : S.b i ∈ R.rootSpace 𝔱 α := hb i
      exact S.b.ne_zero i (by simpa [hz] using hm)
  refine ⟨α, hα, hroot, ?_⟩
  have two : R.complexCartanForm α (R.compactCartanCorootElement α) = 2 := by
    rw [R.compactCartanForm_corootElement ht hα (compactCartanRootNegation R 𝔱 ht α hα).1,
      R.compactCartanCorootEvaluation_self ht hα]
    norm_num
  obtain ⟨E, hE, F, hF, hef⟩ := R.exists_bracket_eq_corootVector ht hα
  let c := (2 : ℂ) / α (R.corootVector 𝔱 α)
  have hneg : R.complexCartanForm (-α) = -R.complexCartanForm α :=
    map_neg (R.complexCartanLinearExtension (𝔱 := 𝔱)) α
  have hf := lie_eq_complexCartanForm R hF
  rw [hneg] at hf
  have br : ∃ e f : L, e ∈ LieModule.weightSpace L ⇑(R.complexCartanForm α) ∧
      f ∈ LieModule.weightSpace L (-⇑(R.complexCartanForm α)) ∧ ⁅e, f⁆ = (R.compactCartanCorootElement α : L) := by
    refine ⟨E, c • F, (LieModule.mem_weightSpace _ _).mpr (lie_eq_complexCartanForm R hE),
      SMulMemClass.smul_mem c ((LieModule.mem_weightSpace _ _).mpr hf), ?_⟩
    rw [lie_smul (R := ℂ) c E F, hef]
    exact congrArg (c • ·) (R.coe_complexCartanOne (R.corootVector 𝔱 α)).symm
  let b : ReflectionRoot H := ⟨_, _, two, br⟩
  have hab : a = b := by
    apply ReflectionRoot.root_injective (R.isSplitCartan_complexified splitCartanOfReductive 𝔱 ht.1)
    exact hroot
  exact congrArg ReflectionRoot.coroot hab

variable [ConnectedSpace G]

private theorem compact_signs (ht : R.IsCompactCartan 𝔱) (lam : W)
    (hreg : R.IsRegularParameter 𝔱 lam) (hint : R.IsAnalyticallyIntegral 𝔱 lam)
    (X₀ : 𝔱) (hX : R.IsRegularElement 𝔱 X₀)
    (hΔ : R.positiveRootsOfForm 𝔱 lam = R.positiveRootsOf 𝔱 X₀)
    (a : ReflectionRoot H) :
    (a.root (-Complex.I • R.complexCartanOne X₀)).im = 0 ∧
    0 < (R.complexCartanForm lam a.coroot).re * (a.root (-Complex.I • R.complexCartanOne X₀)).re := by
  obtain ⟨α, hα, ha, hc⟩ := compact_root R ht X₀ hX a
  rw [ha, hc, map_smul, R.complexCartanForm_one,
    R.compactCartanForm_corootElement ht hα (R.re_eq_zero_of_isAnalyticallyIntegral ht hint),
    R.compactCartanCorootEvaluation_apply, Complex.ofReal_re]
  have hz := (compactCartanRootNegation R 𝔱 ht α hα).1 X₀
  have hn : (α X₀).im ≠ 0 := fun h => hX α hα (Complex.ext hz h)
  have he : 0 < R.rootPairing 𝔱 lam α ↔ 0 < (α X₀).im := by
    simpa only [positiveRootsOfForm, positiveRootsOf, Set.mem_ofPred_eq, hα, true_and] using
      Set.ext_iff.mp hΔ α
  simp [Complex.mul_im, Complex.mul_re, hz]
  rw [mul_assoc]
  refine mul_pos (div_pos (by norm_num) (rootPairing_self_pos R ht hα)) ?_
  rcases hn.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt (mt he.mp h.not_gt))
      (hreg α hα)) h
  · exact mul_pos (he.mpr h) h

theorem compact_dominance (ht : R.IsCompactCartan 𝔱) (lam : W)
    (hreg : R.IsRegularParameter 𝔱 lam) (hint : R.IsAnalyticallyIntegral 𝔱 lam)
    (X₀ : 𝔱) (hX : R.IsRegularElement 𝔱 X₀)
    (hΔ : R.positiveRootsOfForm 𝔱 lam = R.positiveRootsOf 𝔱 X₀)
    (a : ReflectionRoot H) (ha : 0 < (a.root (-Complex.I • R.complexCartanOne X₀)).re) :
    0 < (R.complexCartanForm lam a.coroot).re :=
  pos_of_mul_pos_left (compact_signs R ht lam hreg hint X₀ hX hΔ a).2 ha.le

open Langlands.Archimedean
open private action_hasDerivAt eq_zero_of_coefficient_ode from
  Langlands.Representation.Archimedean.HarishChandraPairOneParameter

section Cyclic

variable (F : GKModule.{u,v,w} R) [FiniteDimensional ℂ F.Space]
  (S : Submodule ℂ F.Space) (hS : ∀ X, ∀ v ∈ S, F.lieAction X v ∈ S)

omit [ConnectedSpace G] in
include hS in
private theorem exp_stable {Y : R.lieAlgebra} (hY : Y ∈ R.realKAlgebra) (t : ℝ)
    (v : F.Space) (hv : v ∈ S) : F.compactAction (R.maximalCompactOneParameter hY t) v ∈ S := by
  let γ := R.maximalCompactOneParameter hY
  have hadd (s t : ℝ) : γ (s + t) = γ s * γ t := Subtype.ext (R.exp_add_smul Y s t)
  have hγ : R.harishChandraPair.IsTangent γ ((1 : ℂ) ⊗ₜ[ℝ] Y) :=
    R.isPairTangent_maximalCompactOneParameter hY
  let D := (F.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y)).restrict (hS _)
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro ℓ hℓ
  let f (s : ℝ) : S →ₗ[ℂ] ℂ := ℓ ∘ₗ F.compactAction (γ s) ∘ₗ S.subtype
  have hderiv (s : ℝ) (u : S) : HasDerivAt (fun r => f r u) (f s (D u)) s :=
    action_hasDerivAt hγ hadd F.compatible ℓ u s
  have hzero : f 0 = 0 := by
    ext u
    change ℓ (F.compactAction (γ 0) u) = 0
    rw [show γ 0 = 1 from (R.isPairTangent_maximalCompactOneParameter hY).1,
      map_one, Module.End.one_apply]
    exact (Submodule.mem_dualAnnihilator ℓ).mp hℓ u u.property
  exact eq_zero_of_coefficient_ode D f hderiv hzero t ⟨v, hv⟩

open Langlands.LinearLieGroup
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

include hS in
private theorem compact_stable (k : R.maximalCompact) : ∀ v ∈ S, F.compactAction k v ∈ S := by
  let P (x : R.maximalCompact) := ∀ v ∈ S, F.compactAction x v ∈ S
  have mul {x y : R.maximalCompact} (hx : P x) (hy : P y) : P (x * y) := by
    intro v hv
    rw [map_mul, Module.End.mul_apply]
    exact hx _ (hy _ hv)
  let e := R.compactUnitsEquiv
  have : ConnectedSpace R.compactToUnits.range :=
    e.toHomeomorph.connectedSpace_iff.mp R.connectedSpace_maximalCompact
  let E := R.isExpLieAlgebra_compactUnits
  have hcc : e k ∈ Subgroup.closure (Set.range E.expG) := by
    rw [E.closure_range_expG, connectedComponentOfOne_eq_top]
    trivial
  have key (x : R.compactToUnits.range) (hx : x ∈ Subgroup.closure (Set.range E.expG)) :
      P (e.symm x) ∧ P (e.symm x)⁻¹ := by
    induction hx using Subgroup.closure_induction with
    | one => simp [P]
    | mul x y _ _ hx hy =>
      rw [map_mul, mul_inv_rev]
      exact ⟨mul hx.1 hy.1, mul hy.2 hx.2⟩
    | inv x _ hx => rw [map_inv, inv_inv]; exact hx.symm
    | mem x hx =>
      obtain ⟨Z, rfl⟩ := hx
      have hZ := R.compactLieAlgebra_eq_map_realKAlgebra.le Z.property
      obtain ⟨Y, hY, hZY⟩ := hZ
      have he : e.symm (E.expG Z) = R.maximalCompactOneParameter hY 1 := by
        apply e.injective
        rw [e.apply_symm_apply]
        apply Subtype.ext
        change expUnit A (Z : A) = R.toUnits (R.exp ((1 : ℝ) • Y))
        rw [one_smul, R.toUnits_exp, ← hZY]
        rfl
      rw [he]
      refine ⟨exp_stable R F S hS hY 1, ?_⟩
      have hn : (R.maximalCompactOneParameter hY 1)⁻¹ = R.maximalCompactOneParameter hY (-1) := by
        apply Subtype.ext
        change (R.exp ((1 : ℝ) • Y))⁻¹ = R.exp ((-1 : ℝ) • Y)
        rw [neg_smul, R.exp_neg]
      rw [hn]
      exact exp_stable R F S hS hY (-1)
  simpa only [e.symm_apply_apply] using (key (e k) hcc).1

private theorem cyclic_top (hirr : F.IsIrreducible) {v : F.Space} (hv : v ≠ 0) :
    cyclicLieSubmodule F.lieAction v = ⊤ := by
  let C := cyclicLieSubmodule F.lieAction v
  have hC : ∀ X, ∀ u ∈ C, F.lieAction X u ∈ C := fun X _ => cyclicLieSubmodule_stable _ _ X
  exact (hirr.2 C (compact_stable R F C hC) hC).resolve_left
    ((Submodule.ne_bot_iff C).mpr ⟨v, mem_cyclicLieSubmodule _ _, hv⟩)

end Cyclic

open private eq_or_im_lt_of_eq_add_rootSum from
  Langlands.Representation.RealReductive.CompactCartanBottomTensorWeight

set_option maxHeartbeats 600000 in
/-- The specified highest weight occurs at the maximum real grade. Only that weight
can shift the infinitesimal character to the translated parameter. -/
theorem compact_weights (ht : R.IsCompactCartan 𝔱) (lam : W)
    (hreg : R.IsRegularParameter 𝔱 lam) (hint : R.IsAnalyticallyIntegral 𝔱 lam)
    (X₀ : 𝔱) (hX : R.IsRegularElement 𝔱 X₀)
    (hΔ : R.positiveRootsOfForm 𝔱 lam = R.positiveRootsOf 𝔱 X₀)
    (μ : W) (F : GKModule.{u,v,w} R) [FiniteDimensional ℂ F.Space] (hirr : F.IsIrreducible)
    (hhw : R.compactCartanHighestWeightSpace (R.positiveRootsOfForm 𝔱 lam) F.lieAction μ ≠ ⊥) :
    let hC := R.isSplitCartan_complexified splitCartanOfReductive 𝔱 ht.1
    let D := -Complex.I • R.complexCartanOne X₀
    let Λ := R.complexCartanForm lam
    let M := R.complexCartanForm μ
    ∃ (b : Module.Basis (Fin (Module.finrank ℂ F.Space)) ℂ F.Space)
      (η : Fin (Module.finrank ℂ F.Space) → H →ₗ[ℂ] ℂ),
      (∀ i (h : H), F.lieAction h (b i) = η i h • b i) ∧
      (∃ i, η i = M ∧ ∀ j, (η j D).re ≤ (η i D).re) ∧
      ∀ j, highestWeightParameterCharacter hC (Λ + η j) = highestWeightParameterCharacter hC (Λ + M) →
        η j = M := by
  classical
  intro hC D Λ M
  rw [hΔ] at hhw
  obtain ⟨f, hfw, hf⟩ := (Submodule.ne_bot_iff _).mp hhw
  obtain ⟨hw, hkill⟩ := R.mem_compactCartanHighestWeightSpace.mp hfw
  let Δ := R.positiveRootsOf 𝔱 (-X₀)
  have hneg : R.IsPositiveSystem 𝔱 Δ :=
    ⟨-X₀, fun α hα => by simpa using hX α hα, rfl⟩
  have hlow : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), F.lieAction Y f = 0 := by
    intro α hα
    apply hkill (-α)
    exact ⟨(compactCartanRootNegation R 𝔱 ht α hα.1).2, by simpa using hα.2⟩
  obtain ⟨hweights, -⟩ := R.compactCartanWeightSpaces_of_cyclic_lowestWeight ht hneg hw hlow
    (cyclic_top R F hirr hf)
  obtain ⟨I, b, wt, i, hi, hb⟩ := R.exists_compactCartanWeightBasis_containing hf hw hweights.1
  have hw₀ : wt i = μ := by
    ext X
    have he : f ∈ R.compactCartanWeightSpace F.lieAction (wt i) := hi ▸ hb i
    exact smul_left_injective (R := ℂ) hf
      ((R.mem_compactCartanWeightSpace.mp he X).symm.trans (R.mem_compactCartanWeightSpace.mp hw X))
  have : Finite I := Module.Finite.finite_basis b
  let _ : Fintype I := Fintype.ofFinite I
  let J := Fin (Module.finrank ℂ F.Space)
  let e : I ≃ J := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  let η (j : J) := R.complexCartanForm (wt (e.symm j))
  have heigen (j : J) (h : H) : F.lieAction h ((b.reindex e) j) = η j h • (b.reindex e) j := by
    rw [Module.Basis.reindex_apply]
    exact mem_lieHomWeightSpace.mp
      (R.compactCartanWeightSpace_eq_lieHomWeightSpace F.lieAction _ ▸ hb (e.symm j)) h
  have hmax (j : J) : (η j D).re ≤ (M D).re := by
    have hne : R.compactCartanWeightSpace F.lieAction (wt (e.symm j)) ≠ ⊥ := fun h =>
      b.ne_zero _ ((Submodule.mem_bot ℂ).mp (h ▸ hb (e.symm j)))
    have hle : (μ (-X₀)).im ≤ (wt (e.symm j) (-X₀)).im := by
      rcases eq_or_im_lt_of_eq_add_rootSum R (-X₀) (Δ := Δ) (fun _ h => h.2)
          (hweights.2 _ hne) with heq | hlt
      · rw [heq]
      · exact hlt.le
    simpa [η, M, D, R.complexCartanForm_one, Complex.mul_re] using hle
  refine ⟨b.reindex e, η, heigen, ⟨e i, ?_, ?_⟩, ?_⟩
  · simp [η, hw₀, M]
  · simpa only [η, e.symm_apply_apply, hw₀, M] using hmax
  · have hs := compact_signs R ht lam hreg hint X₀ hX hΔ
    exact isolated_shift hC D Λ (fun a => (hs a).1) (fun a => (hs a).2) (b.reindex e) η heigen M hmax

end Langlands.RealReductive.JacquetTranslation
