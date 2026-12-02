import Langlands.Representation.GodementJacquet.SimpleAlgebra.CuspidalCoefficientSupport
import Langlands.Representation.GodementJacquet.SupercuspidalMatrixSupport
import Langlands.HarmonicAnalysis.PadicScalarHaarScalingProof
import Langlands.LocalField.Normalization.Continuity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Compact scalar support of cuspidal coefficients -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open Filter Set _root_.Topology
open Langlands.HarmonicAnalysis

section ScalarAction

variable (K : Type*) {B : Type*} [Field K] [Ring B] [Algebra K B]

/-- The central unit obtained from a scalar. -/
def algebraScalarUnit : Kˣ →* Bˣ := Units.map (algebraMap K B).toMonoidHom

theorem algebraScalarUnit_mem_center (a : Kˣ) : algebraScalarUnit K a ∈ Subgroup.center Bˣ := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  exact (Algebra.commutes (a : K) (g : B)).symm

@[simp] theorem algebraScalarUnit_mul_val (a : Kˣ) (g : Bˣ) :
    ((algebraScalarUnit K a * g : Bˣ) : B) = (a : K) • (g : B) := by
  exact (Algebra.smul_def (a : K) (g : B)).symm

/-- The union of the scalar translates of a set of units. -/
def scalarSaturation (C : Set Bˣ) : Set Bˣ :=
  {g | ∃ a : Kˣ, ∃ k ∈ C, g = algebraScalarUnit K a * k}

theorem mem_scalarSaturation_inv {C : Set Bˣ} {g : Bˣ}
    (hg : g⁻¹ ∈ scalarSaturation K C) : g ∈ scalarSaturation K (Inv.inv '' C) := by
  obtain ⟨a, k, hk, ha⟩ := hg
  refine ⟨a⁻¹, k⁻¹, ⟨k, hk, rfl⟩, ?_⟩
  calc
    g = (algebraScalarUnit K a * k)⁻¹ := by rw [← ha, inv_inv]
    _ = algebraScalarUnit K a⁻¹ * k⁻¹ := by
      rw [mul_inv_rev, map_inv]
      exact Subgroup.mem_center_iff.mp
        (Subgroup.inv_mem _ (algebraScalarUnit_mem_center K a)) k⁻¹

variable [TopologicalSpace B] [IsTopologicalRing B]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For an irreducible admissible representation the scalar covariance on every
coefficient is given by the same character. -/
theorem exists_simpleCoefficient_scalarCharacter (ρ : Representation ℂ Bˣ V)
    (ha : Langlands.IsAdmissible ρ) (hi : ρ.IsIrreducible) :
    ∃ ω : Kˣ →* ℂˣ, ∀ f ∈ simpleCoefficients ρ, ∀ (a : Kˣ) (g : Bˣ),
      f ((algebraScalarUnit K a * g : Bˣ) : B) = (ω a : ℂ) * f (g : B) := by
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter ρ ha hi
  let centerMap := (algebraScalarUnit K (B := B)).codRestrict (Subgroup.center Bˣ)
    (algebraScalarUnit_mem_center K)
  refine ⟨χ.comp centerMap, fun f hf a g => ?_⟩
  exact biSmoothMatrixCoefficients_le_centralCovariantFunctions ρ χ hχ hf.1 (centerMap a) g

end ScalarAction

section CompactCutoff

variable {K B : Type*} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
  [T2Space K] [Ring B] [Nontrivial B] [Algebra K B] [FiniteDimensional K B]
  [TopologicalSpace B] [IsModuleTopology K B]

/-- A compact set of algebra elements away from zero cuts a compact scalar saturation
down to a subset of a compact set of units. -/
theorem exists_compact_cutoff_scalarSaturation
    (C : Set Bˣ) (hC : IsCompact C) (S : Set B) (hS : IsCompact S) (hS₀ : (0 : B) ∉ S) :
    ∃ D : Set Bˣ, IsCompact D ∧ ∀ g ∈ scalarSaturation K C, (g : B) ∈ S → g ∈ D := by
  have := IsModuleTopology.isTopologicalRing K B
  have : T2Space B := (finiteDimensionalCoordinates K B).toHomeomorph.isEmbedding.t2Space
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : B) ≠ 0)
  let a (p : B × Bˣ) : K := l (p.1 * (p.2⁻¹ : Bˣ).val)
  have ha : Continuous a := (IsModuleTopology.continuous_of_linearMap l).comp
    (continuous_fst.mul (Units.continuous_val.comp continuous_snd.inv))
  let P : Set (B × Bˣ) := (S ×ˢ C) ∩ {p | p.1 = a p • p.2.val}
  have hP : IsCompact P := (hS.prod hC).inter_right
    (isClosed_eq continuous_fst (ha.smul (Units.continuous_val.comp continuous_snd)))
  have ha₀ (p : P) : a p.val ≠ 0 := by
    intro h
    have hp : p.val.1 = 0 := by simpa [h] using p.property.2
    exact hS₀ (hp ▸ p.property.1.1)
  let au (p : P) : Kˣ := Units.mk0 (a p.val) (ha₀ p)
  have hau : Continuous au := Units.isEmbedding_val₀.continuous_iff.mpr
    (ha.comp continuous_subtype_val)
  have hs : Continuous (algebraScalarUnit K (B := B)) :=
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap K B)).units_map _
  let f (p : P) : Bˣ := algebraScalarUnit K (au p) * p.val.2
  have hf : Continuous f := (hs.comp hau).mul (continuous_snd.comp continuous_subtype_val)
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  refine ⟨Set.range f, isCompact_range hf, ?_⟩
  rintro g ⟨b, k, hk, rfl⟩ hg
  let p : B × Bˣ := (↑(algebraScalarUnit K (B := B) b * k), k)
  have hab : a p = (b : K) := by
    simp only [p, a, algebraScalarUnit_mul_val, smul_mul_assoc, Units.mul_inv, map_smul,
      hl, smul_eq_mul, mul_one]
  have hp : p ∈ P := ⟨⟨hg, hk⟩, by
    change (↑(algebraScalarUnit K (B := B) b * k) : B) = a p • (k : B)
    rw [hab, algebraScalarUnit_mul_val]⟩
  refine ⟨⟨p, hp⟩, ?_⟩
  change algebraScalarUnit K (au ⟨p, hp⟩) * k = _
  rw [show au ⟨p, hp⟩ = b from Units.ext hab]

/-- Multiplication by a test vanishing at zero makes a coefficient with compact
scalar support compactly supported on the unit group. -/
theorem hasCompactSupport_test_mul_of_scalarSaturation
    (Φ : SchwartzBruhat B) (hΦ : Φ 0 = 0) (f : Bˣ → ℂ)
    (C : Set Bˣ) (hC : IsCompact C) (hf : Function.support f ⊆ scalarSaturation K C) :
    HasCompactSupport (fun g : Bˣ => Φ (g : B) * f g) := by
  have : T2Space B := (finiteDimensionalCoordinates K B).toHomeomorph.isEmbedding.t2Space
  have : T2Space Bˣ := (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := K) (A := B)).isEmbedding.t2Space
  have hs : IsClosed (Function.support (Φ : B → ℂ)) :=
    (Φ.locallyConstant.isOpen_fiber 0).isClosed_compl
  have hc : IsCompact (Function.support (Φ : B → ℂ)) := by
    simpa only [HasCompactSupport, tsupport, hs.closure_eq] using Φ.hasCompactSupport
  obtain ⟨D, hD, h⟩ :=
    exists_compact_cutoff_scalarSaturation (K := K) C hC _ hc (fun hz => hz hΦ)
  apply HasCompactSupport.intro hD
  intro g hg
  by_contra hn
  exact hg (h g (hf (right_ne_zero_of_mul hn)) (left_ne_zero_of_mul hn))

end CompactCutoff

section PadicCover

variable {p : ℕ} [Fact p.Prime] {F : PadicField p} (T : F.TopologicalData)
  {B : Type*} [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B] [TopologicalSpace B]

private theorem exists_scalar_shell :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], ∃ S : Set B,
      IsCompact S ∧ (0 : B) ∉ S ∧ ∀ x : B, x ≠ 0 → ∃ a : F.Carrierˣ, (a : F.Carrier) • x ∈ S := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  classical
  let I := Fin (Module.finrank F.Carrier B)
  let e : B ≃ₗ[F.Carrier] (I → F.Carrier) := (Module.finBasis F.Carrier B).equivFun
  let D : Set (I → F.Carrier) := Set.pi Set.univ (fun _ => (T.Integers : Set F.Carrier))
  let E : Set (I → F.Carrier) := ⋃ i, {x | T.normalizedAbs (x i) = 1}
  have hD : IsCompact D := by
    have h := isCompact_pi_infinite (X := fun _ : I => F.Carrier)
      (fun _ => T.isCompact_integers)
    convert h using 1
    ext x
    simp [D, Set.mem_pi]
  have hE : IsClosed E := isClosed_iUnion_of_finite fun i =>
    isClosed_eq (T.continuous_normalizedAbs.comp (continuous_apply i)) continuous_const
  refine ⟨e.symm '' (D ∩ E), (hD.inter_right hE).image
      (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap), ?_, ?_⟩
  · rintro ⟨x, ⟨_, hE'⟩, hx⟩
    have he : x = 0 := e.symm.injective (hx.trans e.symm.map_zero.symm)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hE'
    exact zero_ne_one (by
      simpa only [he, Set.mem_ofPred_eq, Pi.zero_apply, T.normalizedAbs_zero] using hi)
  · intro x hx
    have hx' : e x ≠ 0 := fun h => hx (e.injective (h.trans e.map_zero.symm))
    obtain ⟨i, hi⟩ : ∃ i : I, e x i ≠ 0 := by
      by_contra! h
      exact hx' (funext h)
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset I)
      (fun i => T.normalizedAbs (e x i)) ⟨i, Finset.mem_univ _⟩
    have hjp : 0 < T.normalizedAbs (e x j) :=
      (T.normalizedAbs_pos hi).trans_le (hj i (Finset.mem_univ i))
    have hj' : e x j ≠ 0 := fun h => hjp.ne' (by simp only [h, T.normalizedAbs_zero])
    have hinv : T.normalizedAbs ((e x j)⁻¹) = (T.normalizedAbs (e x j))⁻¹ := by
      have he : T.normalizedAbs ((e x j)⁻¹) * T.normalizedAbs (e x j) = 1 := by
        rw [← T.normalizedAbs_mul, inv_mul_cancel₀ hj', T.normalizedAbs_one]
      simpa only [one_div] using (eq_div_iff hjp.ne').2 he
    let a := (Units.mk0 (e x j) hj')⁻¹
    refine ⟨a, (a : F.Carrier) • e x, ⟨?_, ?_⟩, ?_⟩
    · intro k _
      apply (T.normalizedAbs_le_one_iff_mem_integers _).mp
      change T.normalizedAbs ((e x j)⁻¹ * e x k) ≤ 1
      rw [T.normalizedAbs_mul, hinv, ← div_eq_inv_mul, div_le_one hjp]
      exact hj k (Finset.mem_univ k)
    · apply Set.mem_iUnion.mpr
      refine ⟨j, ?_⟩
      change T.normalizedAbs ((e x j)⁻¹ * e x j) = 1
      rw [inv_mul_cancel₀ hj', T.normalizedAbs_one]
    · rw [map_smul, LinearEquiv.symm_apply_apply]

variable [IsSimpleRing B] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- In a simple p-adic algebra, local vanishing at the nonzero singular points gives
compact scalar support, using scalar covariance of the coefficient. -/
theorem exists_compact_scalarSupport (ρ : Representation ℂ Bˣ V)
    (hc : IsAbsolutelyCuspidal F.Carrier ρ) {f : B → ℂ} (hf : f ∈ simpleCoefficients ρ)
    (ω : F.Carrierˣ →* ℂˣ) (hω : ∀ (a : F.Carrierˣ) (g : Bˣ),
      f ((algebraScalarUnit F.Carrier a * g : Bˣ) : B) = (ω a : ℂ) * f (g : B)) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], ∃ C : Set Bˣ, IsCompact C ∧
      Function.support (fun g : Bˣ => f (g : B)) ⊆ scalarSaturation F.Carrier C := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  have := T.fieldT2
  obtain ⟨S, hSc, hS₀, hS⟩ := exists_scalar_shell T (B := B)
  let D := S ∩ tsupport f
  have hDc : IsCompact D := hSc.inter_right (isClosed_tsupport f)
  have hDu : D ⊆ Set.range (Units.val : Bˣ → B) := by
    rintro x ⟨hxS, hxf⟩
    by_contra hnu
    have he := eventually_simpleCoefficient_eq_zero ρ hc hf (fun h => hS₀ (h ▸ hxS))
      (fun ⟨g, hg⟩ => hnu ⟨g, hg⟩)
    exact (mem_closure_iff_frequently.mp hxf) (he.mono fun _ hy hn => hn hy)
  let C := (Units.val : Bˣ → B) ⁻¹' D
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F.Carrier) (A := B)
  refine ⟨C, hval.isEmbedding.isInducing.isCompact_preimage' hDc hDu, ?_⟩
  intro g hg
  obtain ⟨a, ha⟩ := hS (g : B) g.ne_zero
  let k := algebraScalarUnit F.Carrier a * g
  refine ⟨a⁻¹, k, ?_, ?_⟩
  · refine ⟨?_, subset_tsupport f ?_⟩
    · simpa only [k, algebraScalarUnit_mul_val] using ha
    · change f (k : B) ≠ 0
      rw [show f (k : B) = (ω a : ℂ) * f (g : B) from hω a g]
      exact mul_ne_zero (ω a).ne_zero hg
  · simp only [k, map_inv, inv_mul_cancel_left]

end PadicCover

end Langlands.GodementJacquet.SimpleAlgebra
