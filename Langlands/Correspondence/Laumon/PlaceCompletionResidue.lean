import Langlands.Correspondence.Laumon.PlaceValuationLocalization
import Langlands.FieldTheory.DenseSeparableGeneration
import Langlands.Galois.Local.SpectralProof
import Mathlib.Topology.Algebra.Field

/-! # Reduction at a place under completion -/

open IntermediateField IsLocalRing Langlands.FieldTheory Langlands.LocalGalois
open scoped NNReal Pointwise Topology

namespace Langlands.Henniart.Laumon

private theorem denseRange_place_embedding
    {K Ω F L : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [Algebra K F]
    [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [IsSepClosure F L]
    (hDense : DenseRange (algebraMap K F)) (e : Ω ≃ₐ[K] separableClosure K L) :
    letI : NormedField L := spectralNorm.normedField F L
    DenseRange ((separableClosure K L).val.comp e.toAlgHom) := by
  let : NormedField L := spectralNorm.normedField F L
  let : NormedAlgebra F L := spectralNorm.normedAlgebra F L
  let N := separableClosure K L
  let i := N.val.comp e.toAlgHom
  let S := i.toRingHom.fieldRange.topologicalClosure
  have himage : (algebraMap F L) '' Set.range (algebraMap K F) ⊆ (S : Set L) := by
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    apply i.toRingHom.fieldRange.le_topologicalClosure
    exact ⟨algebraMap K Ω b, (i.commutes b).trans (IsScalarTower.algebraMap_apply K F L b)⟩
  have hF (a : F) : algebraMap F L a ∈ S :=
    closure_minimal himage i.toRingHom.fieldRange.isClosed_topologicalClosure
      (mem_closure_image (continuous_algebraMap F L).continuousAt (hDense a))
  let T : IntermediateField F L := S.toIntermediateField hF
  have hN : (N : Set L) ⊆ T := by
    intro x hx
    change x ∈ S
    apply i.toRingHom.fieldRange.le_topologicalClosure
    exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  have hgen : adjoin F (N : Set L) = ⊤ :=
    (adjoin_separableClosure_of_denseRange hDense L).trans
      ((separableClosure.eq_top_iff F L).mpr inferInstance)
  have hT : ⊤ ≤ T := hgen ▸ adjoin_le_iff.mpr hN
  intro x
  exact hT (mem_top (F := F) (E := L) (x := x))

section

variable {R K Ω F L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω] [IsSepClosure K Ω]
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [Algebra K F]
    [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [IsSepClosure F L]

variable (e : Ω ≃ₐ[K] separableClosure K L)

local notation "v" => spectralValuation F L
local notation "ι" =>
  AlgHom.comp (IntermediateField.val (separableClosure K L)) (AlgEquiv.toAlgHom e)
local notation "B" => integralClosure R Ω
local notation "S" => extensionIntegers F L

attribute [local instance] Ideal.Quotient.field

set_option maxHeartbeats 450000 in
/-- The residue field of a prescribed place of a separable closure agrees with the
residue field of the corresponding completion. The induced residue isomorphism
intertwines the automorphism actions and identifies their inertia kernels. -/
theorem exists_place_completion_residueEquiv (hDense : DenseRange (algebraMap K F))
    (Q : Ideal B) [Q.IsMaximal]
    (hv : ∀ b : B, v (ι b) ≤ 1 ∧ (b ∈ Q ↔ v (ι b) < 1))
    {r : R} (hr : r ≠ 0) (hvr : v (ι (algebraMap R Ω r)) < 1)
    (ρ : Gal(L/F) → Gal(Ω/K)) (hρ : ∀ σ x, ι (ρ σ x) = σ (ι x)) :
    (∀ σ, σ ∈ inertia F L ↔ ρ σ ∈ Q.inertia Gal(Ω/K)) ∧
      ∃ ψ : (B ⧸ Q) ≃+* ResidueField S,
        (∀ (b : B) (c : S), (c : L) = ι b → ψ (Ideal.Quotient.mk Q b) = residue S c) ∧
        ∀ σ (b b' : B), (b' : Ω) = ρ σ b →
          ψ (Ideal.Quotient.mk Q b') = residueHom F L σ (ψ (Ideal.Quotient.mk Q b)) := by
  let : NormedField L := spectralNorm.normedField F L
  let j : B →+* S :=
    ((ι).toRingHom.comp (B).val.toRingHom).codRestrict (S).toSubring fun b ↦ (hv b).1
  let f : B →+* ResidueField S := (residue S).comp j
  have hf (b : B) : f b = 0 ↔ b ∈ Q := by
    change residue S (j b) = 0 ↔ _
    rw [residue_eq_zero_iff]
    exact (v).mem_maximalIdeal_iff.trans (hv b).2.symm
  let ψ₀ := Ideal.Quotient.lift Q f fun b hb ↦ (hf b).mpr hb
  have hmk (b : B) : ψ₀ (Ideal.Quotient.mk Q b) = residue S (j b) :=
    Ideal.Quotient.lift_mk Q f _
  have hψsurj : Function.Surjective ψ₀ := by
    intro y
    obtain ⟨c, rfl⟩ := residue_surjective y
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp (denseRange_place_embedding hDense e) (c : L)
      1 zero_lt_one
    have hclose : v ((c : L) - ι x) < 1 := by
      change ‖(c : L) - ι x‖ < (1 : ℝ)
      rwa [dist_eq_norm] at hx
    have hle : v (ι x) ≤ 1 := by
      rw [show ι x = (c : L) - ((c : L) - ι x) by abel]
      exact ((v).map_sub _ _).trans (max_le c.property hclose.le)
    let c' : S := ⟨ι x, hle⟩
    have hc' : residue S c = residue S c' := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, (v).mem_maximalIdeal_iff]
      exact hclose
    obtain ⟨a, b, hb, hab⟩ :=
      exists_mul_eq_of_valuation_le_one (K := K) ((v).comap (ι).toRingHom) Q hv hr hvr hle
    have hmul : c' * j b = j a := by
      apply Subtype.ext
      change ι x * ι (b : Ω) = ι (a : Ω)
      rw [← map_mul, hab]
    have hab' : residue S c * residue S (j b) = residue S (j a) := by
      rw [hc', ← map_mul, hmul]
    refine ⟨Ideal.Quotient.mk Q a / Ideal.Quotient.mk Q b, ?_⟩
    rw [map_div₀, hmk, hmk]
    exact (div_eq_iff (fun h ↦ hb ((hf b).mp h))).mpr hab'.symm
  let ψ := RingEquiv.ofBijective ψ₀ ⟨ψ₀.injective, hψsurj⟩
  have hψ (b : B) (c : S) (hc : (c : L) = ι b) :
      ψ (Ideal.Quotient.mk Q b) = residue S c :=
    (hmk b).trans (congrArg (residue S) (Subtype.ext hc.symm))
  have haction (σ : Gal(L/F)) (b : B) :
      ψ (Ideal.Quotient.mk Q (ρ σ • b)) = residueHom F L σ (ψ (Ideal.Quotient.mk Q b)) := by
    rw [hψ b (j b) rfl, residueHom_apply]
    exact hψ _ _ (hρ σ b).symm
  refine ⟨?_, ψ, hψ, ?_⟩
  · intro σ
    change residueHom F L σ = 1 ↔ _
    rw [Ideal.mem_inertia]
    constructor
    · intro hs b
      apply Ideal.Quotient.eq.mp
      apply ψ.injective
      rw [haction, hs]
      rfl
    · intro hs
      apply AlgEquiv.ext
      intro y
      obtain ⟨z, rfl⟩ := ψ.surjective y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      change residueHom F L σ (ψ (Ideal.Quotient.mk Q b)) = ψ (Ideal.Quotient.mk Q b)
      rw [← haction σ b, Ideal.Quotient.eq.mpr (hs b)]
  · intro σ b b' hb'
    have heq : b' = ρ σ • b := Subtype.ext hb'
    rw [heq, haction]

end

end Langlands.Henniart.Laumon
