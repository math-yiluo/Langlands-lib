import Langlands.Correspondence.Laumon.Slopes
import Langlands.Correspondence.HenniartLadicGaloisLastBreak

/-! # The single slope of an irreducible ℓ-adic representation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Henniart.Laumon

open FiniteRepresentation LocalNumerical Ramification.Local
open Weil.Local.SepClosed
open VirtualRepresentation.LocalWeil.SepClosed.Ramification
open scoped ValuativeRel

universe uK uΩ uV

section Subspaces

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (N : Subgroup G)

private theorem fixedVectors_eq_top_iff :
    fixedVectors ρ N = ⊤ ↔ N ≤ ρ.ker := by
  constructor
  · intro h n hn
    change ρ n = 1
    apply LinearMap.ext
    intro v
    have hv : v ∈ fixedVectors ρ N := by rw [h]; trivial
    exact hv ⟨n, hn⟩
  · intro h
    apply eq_top_iff.mpr
    intro v _
    change ∀ n : N, ρ n v = v
    intro n
    rw [show ρ n = 1 from h n.property]
    rfl

private theorem fixedVectors_eq_bot_of_nontrivial [N.Normal]
    (hirr : ρ.IsIrreducible) (hN : ¬ N ≤ ρ.ker) :
    fixedVectors ρ N = ⊥ := by
  let S : Subrepresentation ρ :=
    { toSubmodule := fixedVectors ρ N
      apply_mem_toSubmodule := by
        intro g v hv
        change (∀ n : N, ρ n v = v) at hv
        change ∀ n : N, ρ n (ρ g v) = ρ g v
        intro n
        let t : N := ⟨g⁻¹ * n * g, by simpa using (inferInstance : N.Normal).conj_mem n n.property g⁻¹⟩
        have h : (n : G) * g = g * t := by dsimp [t]; group
        rw [← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply, hv t] }
  let : IsSimpleOrder (Subrepresentation ρ) := hirr
  rcases IsSimpleOrder.eq_bot_or_eq_top S with h | h
  · exact congrArg Subrepresentation.toSubmodule h
  · exact (hN ((fixedVectors_eq_top_iff ρ N).mp
      (congrArg Subrepresentation.toSubmodule h))).elim

private theorem coinvariantKernel_eq_bot_of_trivial (hN : N ≤ ρ.ker) :
    Representation.Coinvariants.ker (ρ.comp N.subtype) = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨n, v⟩, rfl⟩
  change ρ n v - v ∈ (⊥ : Submodule k V)
  rw [show ρ n = 1 from hN n.property]
  simp

private theorem coinvariantKernel_eq_top_of_nontrivial [N.Normal]
    (hirr : ρ.IsIrreducible) (hN : ¬ N ≤ ρ.ker) :
    Representation.Coinvariants.ker (ρ.comp N.subtype) = ⊤ := by
  let C := Representation.Coinvariants.ker (ρ.comp N.subtype)
  let S : Subrepresentation ρ :=
    { toSubmodule := C
      apply_mem_toSubmodule := by
        intro g v hv
        have hle : C ≤ C.comap (ρ g) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨⟨n, x⟩, rfl⟩
          let t : N := ⟨g * n * g⁻¹, (inferInstance : N.Normal).conj_mem n n.property g⟩
          have h : g * (n : G) = t * g := by dsimp [t]; group
          change ρ g (ρ n x - x) ∈ C
          rw [map_sub, ← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply]
          exact Representation.Coinvariants.sub_mem_ker t (ρ g x)
        exact hle hv }
  let : IsSimpleOrder (Subrepresentation ρ) := hirr
  rcases IsSimpleOrder.eq_bot_or_eq_top S with h | h
  · have hb : C = ⊥ := congrArg Subrepresentation.toSubmodule h
    exfalso
    apply hN
    intro n hn
    change ρ n = 1
    apply LinearMap.ext
    intro v
    have hv : ρ n v - v ∈ C := Representation.Coinvariants.sub_mem_ker (ρ := ρ.comp N.subtype) ⟨n, hn⟩ v
    rw [hb, Submodule.mem_bot] at hv
    exact sub_eq_zero.mp hv
  · exact congrArg Subrepresentation.toSubmodule h

end Subspaces

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ
local notation "Γ" => Ω ≃ₐ[K] Ω
local notation "H" => localAbsoluteUpperRamificationGroup K Ω
local notation "P" => localWildInertia K Ω
local notation "π" =>
  (@localProjection K _ _ _ _ Ω _ _ _ (IsSepClosure.sep_closed K))

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω] in
private theorem closed_ladicKernel
    (A : FiniteRepresentation.{0, uΩ, uV} E Γ) (hA : IsLadicContinuous ℓ A) :
    IsClosed (A.representation.ker : Set Γ) := by
  let : TopologicalSpace (Module.End E A) := moduleTopology E (Module.End E A)
  let : IsModuleTopology E (Module.End E A) := ⟨rfl⟩
  let b := Module.finBasis E A
  let e := LinearMap.toMatrix b b
  have hc : Continuous (fun g => e (A.representation g)) :=
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap).comp hA
  have he : (fun g => e (A.representation g)) ⁻¹' {e 1} =
      (A.representation.ker : Set Γ) := by
    ext g
    exact e.injective.eq_iff
  rw [← he]
  exact isClosed_singleton.preimage hc

private theorem upperRamification_le_upperPlus {r μ : ℝ} (h : μ < r) :
    H r ≤ upperPlusRamificationGroup K Ω μ :=
  (le_iSup₂ (f := fun (v : ℝ) (_ : μ < v) => H v) r h).trans
    (Subgroup.le_topologicalClosure _)

private theorem upperPlus_le_kernel_of_forall (A : FiniteRepresentation.{0, uΩ, uV} E Γ) (hA : IsLadicContinuous ℓ A)
    {μ : ℝ} (h : ∀ r : ℝ, μ < r → H r ≤ A.representation.ker) :
    upperPlusRamificationGroup K Ω μ ≤ A.representation.ker :=
  Subgroup.topologicalClosure_minimal _ (iSup_le fun r => iSup_le (h r))
    (closed_ladicKernel K Ω ℓ A hA)

/-- At positive indices an upper group acts trivially exactly above the
last break, when the scalar-extended Weil action is continuous and irreducible. -/
theorem ladicGaloisLastBreak_lt_iff_upper_le_ker
    (A : FiniteRepresentation.{0, uΩ, uV} E Γ) (ι : E →+* ℂ)
    (hc : (ladicScalarExtension ℓ ι (restrict (π).toMonoidHom A)).IsContinuous)
    (hi : (ladicScalarExtension ℓ ι (restrict (π).toMonoidHom A)).IsIrreducible)
    {r : ℝ} (hr : 0 < r) :
    ladicGaloisLastBreak K Ω ℓ A < r ↔ H r ≤ A.representation.ker := by
  let B := ladicScalarExtension ℓ ι (restrict (π).toMonoidHom A)
  rw [← lastBreak_ladicScalarExtension_restrict K Ω ℓ A ι]
  refine ((weilIrreduciblePositiveThresholds K Ω B hc hi).2 r hr).trans ?_
  exact (fixedVectors_eq_top_iff B.representation (upperGroup K Ω r)).trans
    (isTrivialAt_ladicScalarExtension_restrict_iff K Ω ℓ A ι hr.le)

private theorem slopeSummand_eq_top_at_lastBreak (A : FiniteRepresentation.{0, uΩ, uV} E Γ) (hA : IsLadicContinuous ℓ A)
    (hi : A.representation.IsIrreducible)
    (h : ∀ r : ℝ, 0 < r → (ladicGaloisLastBreak K Ω ℓ A < r ↔ H r ≤ A.representation.ker)) :
    slopeSummand (MonoidHom.id Γ) A (ladicGaloisLastBreak K Ω ℓ A) = ⊤ := by
  let b := ladicGaloisLastBreak K Ω ℓ A
  have hb := ladicGaloisLastBreak_nonneg K Ω ℓ A
  rcases hb.eq_or_lt with hb | hb
  · have hP : P ≤ A.representation.ker :=
      upperPlus_le_kernel_of_forall K Ω ℓ A hA fun r hr => (h r hr).mp (hb.symm ▸ hr)
    rw [← hb, slopeSummand, ite_eq_left (rfl : (0 : ℝ) = 0), Subgroup.comap_id]
    exact (fixedVectors_eq_top_iff A.representation P).mpr hP
  · have hplus : upperPlusRamificationGroup K Ω b ≤ A.representation.ker :=
      upperPlus_le_kernel_of_forall K Ω ℓ A hA fun r hr => (h r (hb.trans hr)).mp hr
    have hnontriv : ¬ H b ≤ A.representation.ker :=
      fun htriv => (lt_irrefl b) ((h b hb).mpr htriv)
    rw [slopeSummand, ite_eq_right hb.ne', ite_eq_left hb]
    change fixedVectors A.representation (upperPlusRamificationGroup K Ω b) ⊓
      Representation.Coinvariants.ker (A.representation.comp (H b).subtype) = ⊤
    rw [(fixedVectors_eq_top_iff A.representation _).mpr hplus,
      coinvariantKernel_eq_top_of_nontrivial A.representation _ hi hnontriv, inf_top_eq]

private theorem slopeSummand_eq_bot_away_from_lastBreak (A : FiniteRepresentation.{0, uΩ, uV} E Γ)
    (hi : A.representation.IsIrreducible)
    (h : ∀ r : ℝ, 0 < r → (ladicGaloisLastBreak K Ω ℓ A < r ↔ H r ≤ A.representation.ker))
    {μ : ℝ} (hμ : μ ≠ ladicGaloisLastBreak K Ω ℓ A) :
    slopeSummand (MonoidHom.id Γ) A μ = ⊥ := by
  let b := ladicGaloisLastBreak K Ω ℓ A
  have hb : 0 ≤ b := ladicGaloisLastBreak_nonneg K Ω ℓ A
  rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · rw [slopeSummand, ite_eq_right hneg.ne, ite_eq_right hneg.not_gt]
  · have hbpos : 0 < b := hb.lt_of_ne hμ
    have hnontriv : ¬ P ≤ A.representation.ker := by
      intro hP
      have hH : H b ≤ P := upperRamification_le_upperPlus K Ω hbpos
      exact (lt_irrefl b) ((h b hbpos).mpr (hH.trans hP))
    rw [slopeSummand, ite_eq_left (rfl : (0 : ℝ) = 0), Subgroup.comap_id]
    exact fixedVectors_eq_bot_of_nontrivial A.representation P hi hnontriv
  · rw [slopeSummand, ite_eq_right hpos.ne', ite_eq_left hpos]
    change fixedVectors A.representation (upperPlusRamificationGroup K Ω μ) ⊓
      Representation.Coinvariants.ker (A.representation.comp (H μ).subtype) = ⊥
    rcases lt_or_gt_of_ne hμ with hlt | hgt
    · have hnormal : (upperPlusRamificationGroup K Ω μ).Normal := by
        unfold upperPlusRamificationGroup
        exact Subgroup.is_normal_topologicalClosure _
      have hnontriv : ¬ upperPlusRamificationGroup K Ω μ ≤ A.representation.ker := by
        intro hp
        exact (lt_irrefl b) ((h b (hpos.trans hlt)).mpr
          ((upperRamification_le_upperPlus K Ω hlt).trans hp))
      rw [fixedVectors_eq_bot_of_nontrivial A.representation _ hi hnontriv, bot_inf_eq]
    · rw [coinvariantKernel_eq_bot_of_trivial A.representation _ ((h μ hpos).mp hgt),
        inf_bot_eq]

/-- The slope summands of a continuous irreducible ℓ-adic Galois action with
continuous irreducible Weil transport are concentrated in the last upper break. -/
theorem slopeSummand_eq_ite_ladicGaloisLastBreak
    (A : FiniteRepresentation.{0, uΩ, uV} E Γ) (hA : IsLadicContinuous ℓ A)
    (hi : A.representation.IsIrreducible) (ι : E →+* ℂ)
    (hc : (ladicScalarExtension ℓ ι (restrict (π).toMonoidHom A)).IsContinuous)
    (hι : (ladicScalarExtension ℓ ι (restrict (π).toMonoidHom A)).IsIrreducible)
    (μ : ℝ) :
    slopeSummand (MonoidHom.id Γ) A μ =
      if μ = ladicGaloisLastBreak K Ω ℓ A then ⊤ else ⊥ := by
  have h r hr := ladicGaloisLastBreak_lt_iff_upper_le_ker K Ω ℓ A ι hc hι (r := r) hr
  by_cases hμ : μ = ladicGaloisLastBreak K Ω ℓ A
  · rw [hμ, ite_eq_left rfl]
    exact slopeSummand_eq_top_at_lastBreak K Ω ℓ A hA hi h
  · rw [ite_eq_right hμ]
    exact slopeSummand_eq_bot_away_from_lastBreak K Ω ℓ A hi h hμ

/-- For a continuous irreducible ℓ-adic action with continuous irreducible Weil
transport, Laumon's Swan sum is rank times the Galois last upper break. -/
theorem ladicSwan_eq_rank_mul_galoisLastBreak
    (A : FiniteRepresentation.{0, uΩ, uV} E Γ) (hA : IsLadicContinuous ℓ A) (hi : A.representation.IsIrreducible)
    (ι : E →+* ℂ)
    (hc : (ladicScalarExtension ℓ ι (restrict (π).toMonoidHom A)).IsContinuous)
    (hι : (ladicScalarExtension ℓ ι (restrict (π).toMonoidHom A)).IsIrreducible) :
    ladicSwan (MonoidHom.id Γ) A = (A.rank : ℝ) * ladicGaloisLastBreak K Ω ℓ A := by
  let b := ladicGaloisLastBreak K Ω ℓ A
  have h := slopeSummand_eq_ite_ladicGaloisLastBreak K Ω ℓ A hA hi ι hc hι
  unfold ladicSwan
  rw [finsum_eq_single _ b, h, ite_eq_left rfl, finrank_top]
  · change b * (A.rank : ℝ) = (A.rank : ℝ) * b
    exact mul_comm _ _
  · intro μ hμ
    rw [h, ite_eq_right hμ, finrank_bot, Nat.cast_zero, mul_zero]

end Langlands.Henniart.Laumon
