import Langlands.Geometry.FormalGroup.DieudonneCovectorLift
import Langlands.Geometry.FormalGroup.DieudonneCovectorGenerationCriterion
import Langlands.GroupScheme.IntegralModel.FiniteIndexEnlargement.SubHopf
import Mathlib.RingTheory.Noetherian.Nilpotent

/-! # The image of Verschiebung as a Hopf subalgebra -/

noncomputable section

open scoped TensorProduct
open WithConv

namespace Langlands.DieudonneCovectors

open GroupScheme.Cartier.FiniteDual GroupScheme.IntegralModel.FiniteIndexEnlargement.SubHopf

universe u

section Subalgebra

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]

variable (B : Subalgebra k A) (hΔ : ∀ x : B,
  Coalgebra.comul (R := k) (x : A) ∈ LinearMap.range (ι₂ B))

/-- The subbialgebra associated to a coproduct-stable subalgebra of a
commutative Hopf algebra over a field. -/
def subbialgebraInclusion : letI := bialgebra B hΔ; B →ₐc[k] A :=
  letI := bialgebra B hΔ
  BialgHom.ofAlgHom B.val (AlgHom.ext fun _ => rfl)
    (AlgHom.ext fun x => ι₂_comulLin B hΔ x)

theorem subbialgebra_isCocomm : letI := bialgebra B hΔ; Coalgebra.IsCocomm k B := by
  let := bialgebra B hΔ
  constructor
  apply LinearMap.ext
  intro x
  apply ι₂_injective B
  have he (t : B ⊗[k] B) : ι₂ B (TensorProduct.comm k B B t) =
      TensorProduct.comm k A A (ι₂ B t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
  change ι₂ B (TensorProduct.comm k B B (comulLin B hΔ x)) = ι₂ B (comulLin B hΔ x)
  rw [he, ι₂_comulLin, Coalgebra.comm_comul]

end Subalgebra

variable (p : ℕ) [Fact p.Prime] (k A : Type u) [Field k] [CharP k p] [PerfectRing k p]
  [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]

local notation "V" => coordinateVerschiebung p k A
local notation "σ" => frobeniusEquiv k p
local notation "D" => Dual k A

/-- Image of the inverse-Frobenius-semilinear coordinate Verschiebung. -/
def verschiebungImage : Subalgebra k A where
  __ := (coordinateVerschiebungRingHom p k A).range
  algebraMap_mem' c := by
    refine ⟨σ c • (1 : A), ?_⟩
    rw [coordinateVerschiebungRingHom_apply, map_smulₛₗ, coordinateVerschiebung_one]
    change ((σ).symm (σ c)) • (1 : A) = _
    rw [RingEquiv.symm_apply_apply, Algebra.smul_def, mul_one]

local notation "U" => verschiebungImage p k A

theorem mem_verschiebungImage (x : A) : x ∈ U ↔ ∃ a : A, V a = x := Iff.rfl

private theorem comul_image_aux (t : A ⊗[k] A) :
    ∃ s : U ⊗[k] U, ∀ ξ η : D, tensorPair k ξ η (ι₂ U s) =
      (σ).symm (tensorPair k (ξ ^ p) (η ^ p) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨(⟨V a, a, rfl⟩ : U) ⊗ₜ[k] (⟨V b, b, rfl⟩ : U), fun ξ η => ?_⟩
    change tensorPair k ξ η (V a ⊗ₜ[k] V b) = _
    rw [tensorPair_tmul, tensorPair_tmul, map_mul, coordinateVerschiebung_pairing,
      coordinateVerschiebung_pairing]
  | add s t hs ht =>
    obtain ⟨s', hs'⟩ := hs
    obtain ⟨t', ht'⟩ := ht
    exact ⟨s' + t', fun ξ η => by rw [map_add, map_add, hs', ht', map_add, map_add]⟩

theorem comul_verschiebungImage (x : U) :
    Coalgebra.comul (R := k) (x : A) ∈ LinearMap.range (ι₂ U) := by
  obtain ⟨a, ha⟩ := (mem_verschiebungImage p k A _).mp x.property
  obtain ⟨s, hs⟩ := comul_image_aux p k A (Coalgebra.comul a)
  refine ⟨s, tensorPair_ext k fun ξ η => ?_⟩
  have he (f g : D) (b : A) : tensorPair k f g (Coalgebra.comul b) = (f * g) b := by
    rw [LinearMap.convMul_apply]; rfl
  rw [hs, ← ha, he, he, coordinateVerschiebung_pairing, mul_pow]

theorem antipode_verschiebungImage (x : U) : HopfAlgebra.antipode k (x : A) ∈ U := by
  obtain ⟨a, ha⟩ := (mem_verschiebungImage p k A _).mp x.property
  refine ⟨HopfAlgebra.antipode k a, ?_⟩
  rw [coordinateVerschiebungRingHom_apply, ← ha]
  apply (bidualLinear k A).injective
  apply ofConv_injective
  apply LinearMap.ext
  intro ξ
  change ξ (V (HopfAlgebra.antipode k a)) = HopfAlgebra.antipodeAlgHom k D ξ (V a)
  rw [coordinateVerschiebung_pairing, coordinateVerschiebung_pairing, ← map_pow]
  rfl

/-- The Hopf structure on the image of Verschiebung. -/
abbrev verschiebungImageHopf : HopfAlgebra k U :=
  hopfAlgebra U (comul_verschiebungImage p k A) (antipode_verschiebungImage p k A)

attribute [local instance] verschiebungImageHopf

theorem verschiebungImage_isCocomm : Coalgebra.IsCocomm k U :=
  subbialgebra_isCocomm U (comul_verschiebungImage p k A)

/-- Inclusion of the image of Verschiebung as a bialgebra. -/
def verschiebungImageInclusion : U →ₐc[k] A :=
  valBialgHom U (comul_verschiebungImage p k A) (antipode_verschiebungImage p k A)

@[simp] theorem verschiebungImageInclusion_apply (a : U) :
    verschiebungImageInclusion p k A a = a.val := rfl

omit [CharP k p] [PerfectRing k p] in
theorem dual_exists_pow_zero (hnil : ∀ ξ : D, ξ 1 = 0 → IsNilpotent ξ) :
    ∃ n : ℕ, ∀ ξ : D, ξ 1 = 0 → ξ ^ (p ^ n) = 0 := by
  let : IsNoetherianRing D := IsNoetherianRing.of_finite k D
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical D
  refine ⟨n, fun ξ hξ => ?_⟩
  have hmem : ξ ∈ nilradical D := show IsNilpotent ξ from hnil ξ hξ
  have hle : n ≤ p ^ n :=
    n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
  have h := Ideal.pow_le_pow_right (I := nilradical D) hle (Ideal.pow_mem_pow hmem (p ^ n))
  rw [hn] at h
  exact h

theorem dual_pow_zero_verschiebungImage (n : ℕ)
    (hn : ∀ ξ : D, ξ 1 = 0 → ξ ^ (p ^ (n + 1)) = 0) :
    ∀ η : Dual k U, η 1 = 0 → η ^ (p ^ n) = 0 := by
  intro η hη
  let f := verschiebungImageInclusion p k A
  obtain ⟨ξ, rfl⟩ := dualBialgHom_surjective_of_injective f Subtype.val_injective η
  rw [dualBialgHom_apply, map_one] at hη
  rw [← map_pow]
  apply ofConv_injective
  apply LinearMap.ext
  intro a
  obtain ⟨b, hb⟩ := (mem_verschiebungImage p k A _).mp a.property
  change (dualBialgHom f (ξ ^ (p ^ n))) a = 0
  rw [dualBialgHom_apply, show f a = a.val from rfl, ← hb, coordinateVerschiebung_pairing,
    ← pow_mul, ← pow_succ, hn ξ hη]
  simp

end Langlands.DieudonneCovectors
