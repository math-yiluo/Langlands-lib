import Langlands.Endoscopy.LieKernel.RootOrbit
import Langlands.Endoscopy.LieKernel.WeilOrthogonal
import Langlands.Endoscopy.LieKernel.PairingCentroid
import Langlands.Theta.WeilIndex.NormFormShrink
import Langlands.LocalField.FiniteExtensionModuleTopology

/-! # The Weil-index change on one symmetric orbit -/

noncomputable section

open Langlands.HarmonicAnalysis Langlands.Theta Langlands.Endoscopy.TransferFactor

universe u v

namespace Langlands.Endoscopy.LieKernel.RootWeil

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
  [IsModuleTopology F V]

open Classical in
/-- The Weil index on an orbit space identified with a scaled norm form. -/
theorem norm_change {L : Type u} [Field L] [Algebra F L] [FiniteDimensional F L]
    {E : IntermediateField F L} {c : L →ₐ[E] L} {δ : L} (hc : IsQuadraticInvolution c δ)
    (ψ : UnitaryAdditiveCharacter F) {B C : LinearMap.BilinForm F V}
    (hs : B.IsSymm) (hn : B.Nondegenerate) (hs' : C.IsSymm) (hn' : C.Nondegenerate)
    (e : L ≃ₗ[F] V) (t : Eˣ) (ℓ : E →ₗ[F] F)
    (hB : ∀ z, B (e z) (e z) = ℓ (Algebra.norm E z))
    (hC : ∀ z, C (e z) (e z) = ℓ (t * Algebra.norm E z)) :
    weilIndex (fun x => ψ.complex (C x x / 2)) =
      (if ∃ z : L, Algebra.norm E z = t then 1 else -1) *
        weilIndex (fun x => ψ.complex (B x x / 2)) := by
  have : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let : TopologicalSpace E := moduleTopology F E
  have : IsModuleTopology F E := ⟨rfl⟩
  let : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
  let : IsNonarchimedeanLocalField E := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let : TopologicalSpace L := moduleTopology F L
  have : IsModuleTopology F L := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd F L
  have : FiniteDimensional E L := hc.finite
  have : IsModuleTopology E L := by
    let b := (Module.finBasis E L).equivFun.symm
    have h1 : Continuous b := IsModuleTopology.continuous_of_linearMap (b.toLinearMap.restrictScalars F)
    have h2 : Continuous b.symm := IsModuleTopology.continuous_of_linearMap
      (b.symm.toLinearMap.restrictScalars F)
    exact IsModuleTopology.iso (⟨b, h1, h2⟩ : (Fin (Module.finrank E L) → E) ≃L[E] L)
  let φ : AddChar E ℂ := ⟨fun x => ψ.complex (ℓ x / 2), by simp,
    fun x y => by rw [map_add, add_div, AddChar.map_add_eq_mul]⟩
  have hφ : Continuous φ :=
    ψ.continuous_complex.comp ((IsModuleTopology.continuous_of_linearMap ℓ).div_const 2)
  have hne : φ ≠ 1 := by
    intro h
    have hq (x : V) : ψ.complex (B x x / 2) = 1 := by
      obtain ⟨z, rfl⟩ := e.surjective x
      rw [hB]
      exact DFunLike.congr_fun h (Algebra.norm E z)
    apply one_ne_zero (α := L)
    apply e.injective
    rw [map_zero]
    apply hn.1
    intro y
    apply PairingCentroid.eq_zero_of_character ψ
    intro a
    have he := WeilProof.halfPhase_add ψ hs.eq (e 1) (a • y)
    rw [hq, hq, hq, one_mul, one_mul, UnitConjugation.pairingCharacter, map_smul, smul_eq_mul] at he
    exact he.symm
  have tr (A : LinearMap.BilinForm F V) (ha : A.IsSymm) (hd : A.Nondegenerate) :
      weilIndex (fun x => ψ.complex (A x x / 2)) =
        weilIndex (fun z => ψ.complex (A (e z) (e z) / 2)) :=
    WeilProof.weilIndex_halfPhase_linearEquiv ψ ψ (A.compl₁₂ e.toLinearMap e.toLinearMap)
      ha hd e (fun _ => rfl)
  rw [tr C hs' hn', tr B hs hn]
  simp_rw [hB, hC]
  exact weilIndex_mul_norm_shrink hc hφ (fun _ => ψ.norm_complex _) hne t

variable {K X : Type u} [Field K] [CharZero K] [Algebra F K] [IsGalois F K]
  [AddCommGroup X] [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
  {R : Finset X} {a a' : X → Kˣ} {B C : LinearMap.BilinForm F V}

namespace Splitting

variable (D : Splitting V ρ R)

open Classical in
/-- The sign of a symmetric orbit is its root norm character on the ratio. -/
theorem symmetric_change (ψ : UnitaryAdditiveCharacter F) (τ : V ≃ₗ[F] V)
    (ho : D.Opposite B) (ht : ∀ x y, C x y = B x (τ y))
    (ha : IsADatum ρ R a) (ha' : IsADatum ρ R a')
    (hd : ∀ i ∈ R, ∀ v, D.coord i (τ v) = (↑(a' i / a i) : K) • D.coord i v)
    {s : X → Prop} {α : X} (hα : α ∈ R) (hsy : IsSymmetric ρ α)
    (horb : ∀ i, s i ↔ ∃ σ, ρ σ α = i)
    (hs : (B.restrict (D.piece s)).IsSymm) (hn : (B.restrict (D.piece s)).Nondegenerate)
    (hs' : (C.restrict (D.piece s)).IsSymm) (hn' : (C.restrict (D.piece s)).Nondegenerate) :
    weilIndex (fun x : D.piece s => ψ.complex (C x x / 2)) =
      (if IsRootNorm ρ α (a' α / a α) then 1 else -1) *
        weilIndex (fun x : D.piece s => ψ.complex (B x x / 2)) := by
  obtain ⟨σ, hσ⟩ := hsy
  have : FiniteDimensional F (rootField ρ α) := rootField_finite D.stable hα
  obtain ⟨E, c, δ, t, hc, he, hval⟩ := quadratic_root D.stable hα ha ha' hσ
  obtain ⟨e, heq⟩ := D.orbit_equiv hα horb
  have : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  let ℓ := ((B.restrict (D.piece s)) (e 1)).comp (e.toLinearMap.comp E.val.toLinearMap)
  have hm (z : rootField ρ α) (γ : K ≃ₐ[F] K) :
      D.coord (ρ γ α) (e (algebraMap E _ (Algebra.norm E z))) =
      γ (σ (z : K)) • D.coord (ρ γ α) (e z) := by
    rw [hc.algebraMap_norm, heq, heq z, IntermediateField.coe_mul, he, map_mul,
      mul_comm, mul_smul]
  rw [isRootNorm_iff hσ hc he hval]
  refine norm_change hc ψ hs hn hs' hn' e t ℓ (fun z => ?_) (fun z => ?_)
  · exact D.move_scalar ho horb hσ z (e z) (e 1) (e z)
      (e (algebraMap E _ (Algebra.norm E z))) (heq z) (hm z)
  · change C (e z) (e z) = _
    rw [ht]
    refine D.move_scalar ho horb hσ z (e z) (e 1) (τ (e z))
      (e (algebraMap E _ ((t : E) * Algebra.norm E z))) (heq z) ?_
    intro γ
    have hr : (↑(a' (ρ γ α) / a (ρ γ α)) : K) = γ (↑(a' α / a α) : K) :=
      congrArg Units.val (ha.div_galois ha' γ hα)
    rw [hd _ (D.stable.galois_mem _ _ hα), hr, map_mul, heq, IntermediateField.coe_mul,
      hval, map_mul, mul_smul, ← heq, hm, smul_comm]

end Splitting
end Langlands.Endoscopy.LieKernel.RootWeil
