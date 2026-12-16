import Langlands.Covering.KazhdanPatterson.KPAffineIntertwining
import Langlands.Representation.Character.TransportProof
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular

/-! # The trace of a single affine character on the linear group -/

noncomputable section
namespace Langlands.KazhdanPatterson
open MeasureTheory HarmonicAnalysis Hecke GeneralLinear AffineGeneric LevelZero

namespace IsKPCharacterTest

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module ℂ V]
  {H : Subgroup G} {φ : SchwartzBruhat G} {ρ : Representation ℂ G V}
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

private theorem right (hf : IsKPCharacterTest H φ) (hρ : IsSmooth ρ) {a : G} (ha : a ∈ H)
    (v : V) : φ a • integratedAction μ ρ hρ φ (ρ a v) = integratedAction μ ρ hρ φ v := by
  have he : φ a • TestFunction.rightTranslate a⁻¹ φ = φ := by
    ext x
    change φ a * TestFunction.rightTranslate a⁻¹ φ x = φ x
    rw [TestFunction.rightTranslate_apply, mul_comm]
    by_cases hx : x * a⁻¹ ∈ H
    · rw [← hf.2.2 _ hx, inv_mul_cancel_right]
    · have hx' : x ∉ H := fun h => hx (H.mul_mem h (H.inv_mem ha))
      rw [hf.2.1 _ hx, hf.2.1 _ hx', zero_mul]
  rw [Character.integratedAction_right_input, ← LinearMap.smul_apply, ← map_smul, he]

/-- The orbit of a character vector can project nontrivially back onto its
character space only at intertwiners. -/
theorem intertwines (hf : IsKPCharacterTest H φ) (hρ : IsSmooth ρ) {v : V}
    (hv : v ∈ kpTestEigenspace ρ H φ) {g : G} (hg : integratedAction μ ρ hρ φ (ρ g v) ≠ 0) :
    KPIntertwines H φ g := by
  intro a ha b hb hab
  let T := integratedAction μ ρ hρ φ
  have he : φ a • T (ρ (g * b) v) = T (ρ g v) := by
    rw [← hab, map_mul, Module.End.mul_apply]
    exact hf.right μ hρ ha _
  have he' : φ b • T (ρ (g * b) v) = T (ρ g v) := by
    rw [map_mul, Module.End.mul_apply, ← map_smul, ← map_smul, hv b hb]
  have hne : T (ρ (g * b) v) ≠ 0 := fun hz => hg (he.symm.trans (by rw [hz, smul_zero]))
  exact smul_left_injective ℂ hne (he.trans he'.symm)

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem eig_of_inv (a : G) {v : V} (hv : v ≠ 0) {c : ℂ}
    (hc : ρ a⁻¹ v = c • v) : ∀ k : ℕ, ρ (a ^ k) v = (c⁻¹ ^ k) • v := by
  have h : c • ρ a v = v := by
    rw [← map_smul, ← hc, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have hc' : c ≠ 0 := fun he => hv (h.symm.trans (by rw [he, zero_smul]))
  have ha : ρ a v = c⁻¹ • v := by
    exact (inv_smul_smul₀ hc' _).symm.trans (congrArg (c⁻¹ • ·) h)
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, map_mul, Module.End.mul_apply, ha, map_smul, ih, smul_smul, pow_succ']

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- A cyclic bound on the intertwining set gives multiplicity at most one. -/
theorem trace_zero_or_volume (hf : IsKPCharacterTest H φ)
    (ho : IsOpen (H : Set G)) (hc : IsCompact (H : Set G))
    (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible) (R : G)
    (hR : ∀ g ∈ H, R * g * R⁻¹ ∈ H ∧ φ (R * g * R⁻¹) = φ g)
    (h : ∀ g : G, KPIntertwines H φ g → ∃ (z : Subgroup.center G) (k : ℕ) (u : G),
      u ∈ H ∧ g = z.val * (R ^ k * u)) :
    Character.distribution μ ρ ha φ = 0 ∨ Character.distribution μ ρ ha φ = (μ.real (H : Set G) : ℂ) := by
  let S := kpTestEigenspace ρ H φ
  obtain ⟨hS, ht, -⟩ := kpCompactCharacterTrace μ H ho hc φ hf ρ ha
  change FiniteDimensional ℂ S at hS
  change _ = _ * (Module.finrank ℂ S : ℂ) at ht
  rw [ht]
  by_cases hs : S = ⊥
  · left; simp [hs]
  right
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hs
  have hr (v : V) (hv : v ∈ S) : ρ R⁻¹ v ∈ S :=
    kpTestEigenspace.map_mem R⁻¹ (by rw [inv_inv]; exact hR) hv
  let L : Module.End ℂ S := (ρ R⁻¹).restrict hr
  obtain ⟨c, hL⟩ := L.exists_eigenvalue
  obtain ⟨x, hx⟩ := hL.exists_hasEigenvector
  let v := x.val
  have hv : v ≠ 0 := fun he => hx.2 (Subtype.ext he)
  have hev : ρ R⁻¹ v = c • v := congrArg Subtype.val hx.apply_eq_smul
  obtain ⟨χ, ⟨-,hχ⟩, -⟩ := admissibleSchur_centralCharacter ρ ha hi
  let T := integratedAction μ ρ ha.1 φ
  let U := Submodule.span ℂ ({v} : Set V)
  have hvU : v ∈ U := Submodule.mem_span_singleton_self v
  have hall : ⊤ ≤ U.comap T := by
    rw [← FiniteIndexRestriction.span_orbit_eq_top ρ hi hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change T (ρ g v) ∈ U
    by_cases hg : T (ρ g v) = 0
    · rw [hg]; exact U.zero_mem
    obtain ⟨z,k,u,hu,rfl⟩ := h g (hf.intertwines μ ha.1 x.property hg)
    have hu' : ρ u v = φ u⁻¹ • v := by
      have he := x.property u⁻¹ (H.inv_mem hu)
      exact (show φ u⁻¹ • v = ρ u v by
        conv => rhs; rw [← show φ u⁻¹ • ρ u⁻¹ v = v from he]
        rw [map_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Module.End.one_apply]).symm
    rw [map_mul, Module.End.mul_apply, hχ, map_mul, Module.End.mul_apply, hu', map_smul,
      map_smul, eig_of_inv R hv hev, map_smul, map_smul]
    have ht' : T v = (μ.real (H : Set G) : ℂ) • v := hf.action μ ho ha.1 x.property
    rw [ht']
    exact U.smul_mem _ (U.smul_mem _ (U.smul_mem _ (U.smul_mem _ hvU)))
  have hμ : (μ.real (H : Set G) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_ne_zero.mpr ⟨ho.measure_ne_zero μ ⟨1,H.one_mem⟩, hc.measure_lt_top.ne⟩)
  have he : S = U := by
    refine le_antisymm (fun w hw => ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.property))
    have htw : T w ∈ U := hall (show w ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
    rw [show T w = _ from hf.action μ ho ha.1 hw] at htw
    exact (U.smul_mem_iff hμ).mp htw
  rw [he, show Module.finrank ℂ U = 1 from finrank_span_singleton hv, Nat.cast_one, mul_one]

end IsKPCharacterTest

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- An affine character with equal nonzero weights occurs with multiplicity
zero or one, expressed in terms of its unnormalized test trace. -/
def KPAffineLinearTraceStatement : Prop :=
  ∀ {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {m : ℕ} {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ} {t : Residue F},
    Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ → ψ ≠ 1 → t ≠ 0 →
    ∀ [MeasurableSpace (GeneralLinear (m+1) F)] [BorelSpace (GeneralLinear (m+1) F)]
      (μ : Measure (GeneralLinear (m+1) F)) [μ.IsHaarMeasure]
      {V : Type*} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear (m+1) F) V) (ha : IsAdmissible ρ), ρ.IsIrreducible →
      let f := affineGenericTest ϖ ψ (fun _ : Fin (m+1) => t)
      Character.distribution μ ρ ha f = 0 ∨
      Character.distribution μ ρ ha f = (μ.real (iwahoriRadical (F := F) m : Set (GeneralLinear (m+1) F)) : ℂ)

theorem kpAffineLinearTrace : KPAffineLinearTraceStatement := by
  intro F _ _ _ _ m ϖ ψ t hϖ hψ ht _ _ μ _ V _ _ ρ ha hi f
  have := BaseChange.generalLinear_isMulRightInvariant F _ μ
  apply IsKPCharacterTest.trace_zero_or_volume μ (isKPCharacterTest_affineGenericTest hϖ ψ _)
    isOpen_iwahoriRadical isCompact_iwahoriRadical ha hi (kpAffineRotation m ϖ)
  · intro g hg
    have h := (kpAffineRotation_properties m hϖ).2 g hg
    exact ⟨h.1, h.2 ψ t⟩
  · intro g hg
    obtain ⟨z,k,u,hu,he⟩ := kpAffineIntertwining hϖ hψ ht g hg
    exact ⟨scalarToCenter z, k, u, hu, he⟩

end Langlands.KazhdanPatterson
