import Langlands.Representation.RealReductive.ParabolicRootTrace
import Langlands.Representation.RealReductive.ParabolicNilradicalContraction
import Langlands.Representation.RealReductive.InductionExtension
import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialEquivHaarChar
import Langlands.Analysis.Local.ModularCharacterContinuity
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction

/-!
# The modular character of the parabolic subgroup `M A N`

For a parabolic pair `P` of a linear real reductive group `R`, the closed subgroup
`P.inducingSubgroup = Z_G(A) N = M A N` of `G` has modular character
`Δ(m exp(H) n) = e^{2ρ(H)}` (`modularCharacter_inducingSubgroup`), with the orientation of
Mathlib's `modularCharacter`. The computation takes place in the image
`P.parabolicUnits = Z_G(A) N_q` in `𝔸ˣ`, a semidirect product of `Z_G(A)` and `N_q`:

* on `N_q` the modular character is trivial, because conjugation by the powers of
  `q = exp H₀` contracts `N_q` to the identity and the modular character is continuous;
* at `exp X`, `X ∈ 𝔞`, it is the modular character of `Z_G(A)` (trivial there, since `exp X`
  is central in `Z_G(A)`) times the Haar modulus of conjugation on `N_q`, which is
  `|det Ad(exp X)|` on the Lie algebra `𝔫` of `N_q`, that is `e^{2ρ(X)}`;
* on `M` it is trivial: restricted to `Z_G(A)` it is a continuous positive character, and
  every continuous character of `Z_G(A)` into `ℝˣ` squares to `1` on `M` by the definition
  of `M`.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal
open Langlands.LinearLieGroup Langlands.Shimura

universe u v

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-! ## The group `Z_G(A) N_q` in `𝔸ˣ` -/

/-- The Lie algebra of the contracting subgroup `N_q` is the nilradical `𝔫`. -/
theorem lieSubmodule_contractUnits :
    lieSubmodule P.contractUnits P.isClosed_contractUnits = P.nilradical := by
  change lieSubmodule (contractionSubgroup R.toUnits.range P.regularUnit)
    (isClosed_contractionSubgroup R.isClosed_range P.regularUnit) = _
  rw [lieSubmodule_contractionSubgroup R.isClosed_range, ← R.lieAlgebra_toSubmodule,
    P.nilradical_eq_lieAlgebra_inf_contractionSpace]

local instance instSecondCountableUnits : SecondCountableTopology 𝔸ˣ :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

local instance instMeasurableSpaceUnitsSubgroup (H : Subgroup 𝔸ˣ) : MeasurableSpace H := borel H

local instance instBorelSpaceUnitsSubgroup (H : Subgroup 𝔸ˣ) : BorelSpace H := ⟨rfl⟩

instance instLocallyCompactParabolicUnits : LocallyCompactSpace P.parabolicUnits :=
  (isExpLieAlgebra_of_isClosed _ P.isClosed_parabolicUnits).locallyCompactSpace

instance instLocallyCompactLeviUnits : LocallyCompactSpace P.leviUnits :=
  (isExpLieAlgebra_of_isClosed _ P.isClosed_leviUnits).locallyCompactSpace

instance instLocallyCompactContractUnits : LocallyCompactSpace P.contractUnits :=
  (isExpLieAlgebra_of_isClosed _ P.isClosed_contractUnits).locallyCompactSpace

/-- `Z_G(A) N_q` is the semidirect product of `Z_G(A)` and `N_q`. -/
theorem isSemidirectDecomposition_parabolicUnits :
    Aubert.General.IsSemidirectDecomposition P.parabolicUnits P.leviUnits P.contractUnits := by
  refine ⟨P.leviUnits_le_parabolicUnits, P.contractUnits_le_parabolicUnits, ?_, ?_⟩
  · intro u hu
    obtain ⟨z, hz, n, hn, rfl⟩ := P.mem_parabolicUnits_iff.mp hu
    exact Subgroup.mul_mem _ (P.leviUnits_le_normalizer hz) (Subgroup.le_normalizer hn)
  · refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      intro x hz hn
      exact Subtype.ext (Subgroup.disjoint_def.mp P.disjoint_leviUnits_contractUnits hz hn)
    · ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨z, hz, n, hn, h⟩ := P.mem_parabolicUnits_iff.mp x.2
      exact Set.mem_mul.mpr ⟨⟨z, P.leviUnits_le_parabolicUnits hz⟩, hz,
        ⟨n, P.contractUnits_le_parabolicUnits hn⟩, hn, Subtype.ext h⟩

/-- The projection of the semidirect product is `z n ↦ z`. -/
theorem projection_parabolicUnits :
    P.isSemidirectDecomposition_parabolicUnits.projection = P.leviPart :=
  MonoidHom.ext fun p =>
    (P.isSemidirectDecomposition_parabolicUnits.projection_eq_iff p _).mpr
      (P.leviPartUnit_inv_mul_mem p)

theorem continuous_projection_parabolicUnits :
    Continuous P.isSemidirectDecomposition_parabolicUnits.projection := by
  rw [projection_parabolicUnits]
  exact P.continuous_leviPart

theorem regularUnit_mem_leviUnits : P.regularUnit ∈ P.leviUnits :=
  P.expUnit_splitPart_mem_leviUnits P.regular_mem

/-- **The modular character of `Z_G(A) N_q` is trivial on `N_q`**, which is contracted to the
identity by conjugation with the inverse powers of `q = exp H₀`. -/
theorem modularCharacter_parabolicUnits_of_mem_contractUnits (n : P.parabolicUnits)
    (hn : (n : 𝔸ˣ) ∈ P.contractUnits) : modularCharacter n = 1 := by
  let a : P.parabolicUnits :=
    ⟨P.regularUnit, P.leviUnits_le_parabolicUnits P.regularUnit_mem_leviUnits⟩
  have hlim : Tendsto (fun m : ℕ => MulAut.conj (a ^ m)⁻¹ n) atTop (𝓝 1) := by
    apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    exact (mem_contractionSubgroup.mp hn).2
  have h := Langlands.Haar.continuous_modularCharacter_of_locallyCompact.continuousAt.tendsto.comp
    hlim
  have heq : (fun m : ℕ => modularCharacter (MulAut.conj (a ^ m)⁻¹ n)) =
      fun _ => modularCharacter n := by
    funext m
    rw [MulAut.conj_apply, inv_inv]
    calc
      _ = modularCharacter n * modularCharacter ((a ^ m)⁻¹ * a ^ m) := by
        simp only [map_mul]
        ac_rfl
      _ = _ := by simp
  rw [Function.comp_def, heq, map_one] at h
  exact tendsto_nhds_unique h tendsto_const_nhds |>.symm

/-- `exp X` for `X ∈ 𝔞` is central in `Z_G(A)`, so the modular character of `Z_G(A)` is
trivial there. -/
theorem modularCharacter_leviUnits_expUnit (X : P.splitPart) :
    modularCharacter (⟨expUnit 𝔸 (X : 𝔸), P.expUnit_splitPart_mem_leviUnits X.2⟩ :
      P.leviUnits) = 1 := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [Aubert.General.modularCharacter_eq_innerConjugation]
  have he : Aubert.General.innerConjugation
      (⟨expUnit 𝔸 (X : 𝔸), P.expUnit_splitPart_mem_leviUnits X.2⟩ : P.leviUnits) =
        ContinuousMulEquiv.refl _ := by
    ext z
    have hc : Commute ((z : 𝔸ˣ) : 𝔸) (expUnit 𝔸 (X : 𝔸) : 𝔸) := by
      rw [coe_expUnit]
      exact (z.2.2 X X.2).exp_right
    change (expUnit 𝔸 (X : 𝔸) : 𝔸) * ((z : 𝔸ˣ) : 𝔸) * ((expUnit 𝔸 (X : 𝔸))⁻¹ : 𝔸ˣ) =
      ((z : 𝔸ˣ) : 𝔸)
    rw [← hc.eq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [he, mulEquivHaarChar_refl]

/-- The Haar modulus of conjugation by `exp X` on `N_q` is `e^{2ρ(X)}`. -/
theorem restrictCharacter_contractUnits_expUnit (X : P.splitPart) :
    ((HaarModulus.restrictCharacter P.contractUnits P.leviUnits P.leviUnits_le_normalizer
      ⟨expUnit 𝔸 (X : 𝔸), P.expUnit_splitPart_mem_leviUnits X.2⟩ : ℝ≥0ˣ) : ℝ) =
      Real.exp (2 * P.rho X) := by
  have ha := P.leviUnits_le_normalizer (P.expUnit_splitPart_mem_leviUnits X.2)
  have hN := isExpLieAlgebra_of_isClosed _ P.isClosed_contractUnits
  rw [HaarModulus.restrictCharacter_apply, HaarModulus.normalizerCharacter_apply]
  change (mulEquivHaarChar (HaarModulus.normalizerConj P.contractUnits ⟨_, ha⟩) : ℝ) = _
  rw [hN.mulEquivHaarChar_normalizerConj _ ha,
    P.det_unitConjugation_nilradical X P.lieSubmodule_contractUnits _ (fun _ => rfl)]
  exact abs_of_pos (Real.exp_pos _)

/-- **The modular character of `Z_G(A) N_q` at `exp X`** is `e^{2ρ(X)}` for `X ∈ 𝔞`. -/
theorem modularCharacter_parabolicUnits_expUnit (X : P.splitPart) :
    (modularCharacter (⟨expUnit 𝔸 (X : 𝔸),
      P.leviUnits_le_parabolicUnits (P.expUnit_splitPart_mem_leviUnits X.2)⟩ :
        P.parabolicUnits) : ℝ) = Real.exp (2 * P.rho X) := by
  have h := P.isSemidirectDecomposition_parabolicUnits.modularCharacter_levi
    P.continuous_projection_parabolicUnits
    ⟨expUnit 𝔸 (X : 𝔸), P.expUnit_splitPart_mem_leviUnits X.2⟩
  rw [h, NNReal.coe_mul, P.modularCharacter_leviUnits_expUnit, NNReal.coe_one, one_mul]
  exact P.restrictCharacter_contractUnits_expUnit X

/-! ## The subgroup `Z_G(A) N = M A N` of `G` -/

/-- The preimage in `G` of an element of `Z_G(A) N_q` lies in `Z_G(A) N`. -/
theorem toUnits_rangeEquiv_symm_mem (u : P.parabolicUnits) :
    R.rangeEquiv.symm ⟨(u : 𝔸ˣ), P.parabolicUnits_le_range u.2⟩ ∈ P.inducingSubgroup := by
  change R.toUnits (R.rangeEquiv.symm ⟨(u : 𝔸ˣ), P.parabolicUnits_le_range u.2⟩) ∈
    P.parabolicUnits
  rw [R.toUnits_rangeEquiv_symm]
  exact u.2

/-- `R.toUnits` identifies `Z_G(A) N` with `Z_G(A) N_q` as topological groups. -/
def inducingEquiv : P.inducingSubgroup ≃ₜ* P.parabolicUnits :=
  { toFun := fun s => ⟨R.toUnits (s : G), s.2⟩
    invFun := fun u => ⟨R.rangeEquiv.symm ⟨(u : 𝔸ˣ), P.parabolicUnits_le_range u.2⟩,
      P.toUnits_rangeEquiv_symm_mem u⟩
    left_inv := fun _ => Subtype.ext (R.rangeEquiv.symm_apply_eq.mpr (Subtype.ext rfl))
    right_inv := fun _ => Subtype.ext (R.toUnits_rangeEquiv_symm _)
    map_mul' := fun s t => Subtype.ext (map_mul R.toUnits (s : G) t)
    continuous_toFun := (R.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun :=
      (R.rangeEquiv.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }

@[simp] theorem coe_inducingEquiv (s : P.inducingSubgroup) :
    ((P.inducingEquiv s : P.parabolicUnits) : 𝔸ˣ) = R.toUnits (s : G) :=
  rfl

instance instLocallyCompactInducingSubgroup : LocallyCompactSpace P.inducingSubgroup :=
  P.inducingEquiv.toHomeomorph.isClosedEmbedding.locallyCompactSpace

theorem modularCharacter_inducingEquiv (s : P.inducingSubgroup) :
    modularCharacter s = modularCharacter (P.inducingEquiv s) :=
  (Aubert.General.modularCharacter_continuousMulEquiv P.inducingEquiv s).symm

theorem modularCharacter_inducing_of_mem_nilradicalSubgroup (n : P.inducingSubgroup)
    (hn : (n : G) ∈ P.nilradicalSubgroup) : modularCharacter n = 1 := by
  rw [modularCharacter_inducingEquiv]
  exact P.modularCharacter_parabolicUnits_of_mem_contractUnits _
    (P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn)

theorem modularCharacter_inducing_splitPartExp (H : P.splitPart) :
    (modularCharacter (⟨P.splitPartExp H,
      P.leviSubgroup_le_inducingSubgroup (P.splitPartExp H).2⟩ : P.inducingSubgroup) : ℝ) =
      Real.exp (2 * P.rho H) := by
  rw [modularCharacter_inducingEquiv]
  have he : P.inducingEquiv ⟨P.splitPartExp H,
      P.leviSubgroup_le_inducingSubgroup (P.splitPartExp H).2⟩ =
      ⟨expUnit 𝔸 (H : 𝔸),
        P.leviUnits_le_parabolicUnits (P.expUnit_splitPart_mem_leviUnits H.2)⟩ :=
    Subtype.ext (by
      rw [coe_inducingEquiv]
      exact R.toUnits_exp _)
  rw [he]
  exact P.modularCharacter_parabolicUnits_expUnit H

/-- The modular character of `Z_G(A) N` restricted to `Z_G(A)`, as a continuous character
into `ℝˣ`. -/
def leviModularCharacter : P.leviSubgroup →* ℝˣ :=
  (Units.map (NNReal.toRealHom : ℝ≥0 →+* ℝ).toMonoidHom).comp
    ((modularCharacter.comp
      (Subgroup.inclusion P.leviSubgroup_le_inducingSubgroup)).toHomUnits)

theorem coe_leviModularCharacter (z : P.leviSubgroup) :
    ((P.leviModularCharacter z : ℝˣ) : ℝ) =
      (modularCharacter (Subgroup.inclusion P.leviSubgroup_le_inducingSubgroup z) : ℝ) :=
  rfl

theorem continuous_leviModularCharacter : Continuous P.leviModularCharacter := by
  have hc : Continuous fun z : P.leviSubgroup =>
      (modularCharacter (Subgroup.inclusion P.leviSubgroup_le_inducingSubgroup z) : ℝ) :=
    NNReal.continuous_coe.comp
      (Langlands.Haar.continuous_modularCharacter_of_locallyCompact.comp
        (continuous_inclusion P.leviSubgroup_le_inducingSubgroup))
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  have he : (fun z => ((P.leviModularCharacter z)⁻¹ : ℝˣ).val) =
      (fun z => ((P.leviModularCharacter z : ℝˣ) : ℝ)) ∘ fun z => z⁻¹ := by
    funext z
    simp only [Function.comp_apply, map_inv]
  rw [he]
  exact hc.comp continuous_inv

/-- **The modular character of `Z_G(A) N` is trivial on `M`.** -/
theorem modularCharacter_inducing_of_mem_zeroLeviSubgroup (m : P.inducingSubgroup)
    (hm : (m : G) ∈ P.zeroLeviSubgroup) : modularCharacter m = 1 := by
  obtain ⟨hz, hχ⟩ := hm
  have h2 := hχ P.leviModularCharacter P.continuous_leviModularCharacter
  have h2' := congrArg (fun x : ℝˣ => (x : ℝ)) h2
  simp only [Units.val_pow_eq_pow_val, Units.val_one, coe_leviModularCharacter] at h2'
  have hm' : Subgroup.inclusion P.leviSubgroup_le_inducingSubgroup ⟨(m : G), hz⟩ = m := rfl
  rw [hm'] at h2'
  exact NNReal.coe_eq_one.mp ((pow_eq_one_iff_of_nonneg (NNReal.coe_nonneg _)
    two_ne_zero).mp h2')

/-- **The modular character of `M A N`**: `Δ(m exp(H) n) = e^{2ρ(H)}`, where
`H = P.splitCoord (P.inducingLevi s)` is the `𝔞`-coordinate of the `Z_G(A)`-component of `s`. -/
theorem modularCharacter_inducingSubgroup (s : P.inducingSubgroup) :
    (modularCharacter s : ℝ) = Real.exp (2 * P.rho (P.splitCoord (P.inducingLevi s))) := by
  obtain ⟨z, hz, n, hn, hzn⟩ := P.exists_eq_mul_of_mem_inducingSubgroup s.2
  have hL : P.inducingLevi s = ⟨z, hz⟩ := Subtype.ext (P.inducingLevi_eq hz hn hzn)
  rw [hL]
  set w : P.leviSubgroup := ⟨z, hz⟩
  let m : P.inducingSubgroup :=
    ⟨P.zeroLeviPart w, P.leviSubgroup_le_inducingSubgroup (P.zeroLeviPart w).2.fst⟩
  let a : P.inducingSubgroup := ⟨P.splitPartExp (P.splitCoord w),
    P.leviSubgroup_le_inducingSubgroup (P.splitPartExp (P.splitCoord w)).2⟩
  let n' : P.inducingSubgroup := ⟨n, P.nilradicalSubgroup_le_inducingSubgroup hn⟩
  have hs : s = m * a * n' := by
    apply Subtype.ext
    change (s : G) = (P.zeroLeviPart w : G) * (P.splitPartExp (P.splitCoord w) : G) * n
    rw [P.zeroLeviPart_mul_splitPartExp w, ← hzn]
  rw [hs, map_mul, map_mul, P.modularCharacter_inducing_of_mem_nilradicalSubgroup n' hn,
    P.modularCharacter_inducing_of_mem_zeroLeviSubgroup m (P.zeroLeviPart w).2, one_mul, mul_one]
  exact P.modularCharacter_inducing_splitPartExp _

end Langlands.RealReductive.ParabolicPair
