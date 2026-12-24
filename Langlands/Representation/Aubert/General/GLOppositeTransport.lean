import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Aubert.GeneralLinearModulusCompatibilityProof
import Langlands.Representation.Induction.InverseTranspose
import Langlands.Representation.Parabolic.OppositeInducedMapSurjectivity
import Langlands.Group.GL.InverseTransposeIwahoriProof

/-! # Transporting normalized induction to a lower matrix parabolic -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace Langlands.Aubert.General.RationalPointFamily.GL
open Langlands.GeneralLinear

variable {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
  [NonarchimedeanGroup H] {P M U : Subgroup H}
  (d : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set H))
  {n : ℕ} (B : BlockShape n)

omit [LocallyCompactSpace H] [NonarchimedeanGroup H] in
private theorem lower_projection {k : Type u} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    (θ : H ≃ₜ* Langlands.GeneralLinear n k) (L : M ≃ₜ* B.Levi k)
    (hP : ∀ x, x ∈ P ↔ θ x ∈ B.oppositeParabolic k)
    (hU : ∀ x, x ∈ U ↔ θ x ∈ B.oppositeUnipotentSubgroup k)
    (hL : ∀ m : M, B.leviEmbedding k (L m) = θ m.val) (q : P) :
    L (d.projection q) = B.oppositeLeviProjection k (GroupTransport.subgroupEquiv θ hP q) := by
  let p := GroupTransport.subgroupEquiv θ hP q
  let m := L (d.projection q)
  have hx := (hU _).mp (d.projection_inv_mul_mem q)
  rw [map_mul, map_inv, ← hL] at hx
  have hh : (B.oppositeLeviInParabolic k m)⁻¹ * p ∈ B.oppositeUnipotentRadical k := by
    obtain ⟨z, hz, he⟩ := hx
    exact (Subtype.ext he : z = (B.oppositeLeviInParabolic k m)⁻¹ * p) ▸ hz
  change B.oppositeLeviProjection k ((B.oppositeLeviInParabolic k m)⁻¹ * p) = 1 at hh
  rw [map_mul, map_inv, BlockShape.oppositeLeviProjection_section, inv_mul_eq_one] at hh
  exact hh

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (D : F.TopologicalData)

/-- The positive half of the radical's Haar modulus becomes the lower
matrix half modulus. Inverse transpose reduces this to the upper formula. -/
theorem lower_half : letI := D.topology
    ∀ (θ : H ≃ₜ* Langlands.GeneralLinear n F.Carrier)
      (hP : ∀ x, x ∈ P ↔ θ x ∈ B.oppositeParabolic F.Carrier)
      (_hU : ∀ x, x ∈ U ↔ θ x ∈ B.oppositeUnipotentSubgroup F.Carrier) (q : P),
    HaarModulus.closedHalfCharacter U hu P d.le_normalizer q =
      D.oppositeParabolicHalfModulus B (GroupTransport.subgroupEquiv θ hP q) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let := D.generalLinearLocallyCompactSpace n
  let := D.generalLinearNonarchimedean n
  intro θ hP hU q
  let e := θ.trans (inverseTransposeContinuous n F.Carrier)
  have hp : ∀ x, x ∈ P ↔ e x ∈ B.parabolic F.Carrier := by
    intro x
    change x ∈ P ↔ inverseTranspose n F.Carrier (θ x) ∈ B.parabolic F.Carrier
    rw [← B.inverseTranspose_mem_oppositeParabolic_iff, inverseTranspose_involutive, hP]
  have hr : ∀ x, x ∈ U ↔ e x ∈ B.unipotentSubgroup F.Carrier := by
    intro x
    change x ∈ U ↔ inverseTranspose n F.Carrier (θ x) ∈ B.unipotentSubgroup F.Carrier
    rw [B.inverseTranspose_mem_unipotentSubgroup_iff, hU]
  rw [GroupTransport.closedHalfCharacter_transport e hr hp (B.isClosed_unipotentSubgroup F.Carrier)
    hu B.generalSemidirectDecomposition.le_normalizer d.le_normalizer q,
    B.generalHalfCharacter_eq (D.leviModulus B) (D.isOpen_ker_leviModulus B)
      (Parabolic.generalLinearModulusCompatibility F D B)]
  have heq : GroupTransport.subgroupEquiv e hp q =
      B.oppositeToUpperInverseTranspose F.Carrier (GroupTransport.subgroupEquiv θ hP q) :=
    Subtype.ext rfl
  rw [heq]
  exact D.parabolicHalfModulus_oppositeToUpperInverseTranspose B
    (GroupTransport.subgroupEquiv θ hP q)

/-- Pulling a matrix induced representation back along the ambient chart
recovers normalized induction of the original Levi representation. -/
def lowerInductionEquiv : letI := D.topology
    ∀ (θ : H ≃ₜ* Langlands.GeneralLinear n F.Carrier) (L : M ≃ₜ* B.Levi F.Carrier)
      (_hP : ∀ x, x ∈ P ↔ θ x ∈ B.oppositeParabolic F.Carrier)
      (_hU : ∀ x, x ∈ U ↔ θ x ∈ B.oppositeUnipotentSubgroup F.Carrier)
      (_hL : ∀ m : M, B.leviEmbedding F.Carrier (L m) = θ m.val)
      (σ : SmoothRep.{0,u,v} ℂ M),
    ((normalizedInductionFunctor d hu).obj σ).representation.Equiv
      (((D.normalizedOppositeParabolicInductionFunctor B).obj
        (SmoothRep.pullback L.symm σ)).representation.comp θ.toMonoidHom) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  intro θ L hP hU hL σ
  let ρ := σ.representation.comp L.symm.toMonoidHom
  let τ := twist (D.oppositeParabolicHalfModulus B) (ρ.comp (B.oppositeLeviProjection F.Carrier))
  refine (Induction.precomposeSmoothInducedGroupEquiv (σ := τ)
    (τ := inducingRepresentation d hu σ) θ (GroupTransport.subgroupEquiv θ hP).toMulEquiv
    (fun _ => rfl) ?_).symm
  intro q
  change (D.oppositeParabolicHalfModulus B (GroupTransport.subgroupEquiv θ hP q) : ℂ) •
      σ.representation (L.symm (B.oppositeLeviProjection F.Carrier
        (GroupTransport.subgroupEquiv θ hP q))) =
    (HaarModulus.closedHalfCharacter U hu P d.le_normalizer q : ℂ) • σ.representation (d.projection q)
  rw [lower_half d hu B D θ hP hU, ← lower_projection d B θ L hP hU hL, L.symm_apply_apply]

/-- A surjection of Levi representations along the block chart induces a
surjection along the ambient chart, allowing distinct carrier universes. -/
theorem lowerInduction_surjective : letI := D.topology
    ∀ (θ : H ≃ₜ* Langlands.GeneralLinear n F.Carrier) (L : M ≃ₜ* B.Levi F.Carrier)
      (_hP : ∀ x, x ∈ P ↔ θ x ∈ B.oppositeParabolic F.Carrier)
      (_hU : ∀ x, x ∈ U ↔ θ x ∈ B.oppositeUnipotentSubgroup F.Carrier)
      (_hL : ∀ m : M, B.leviEmbedding F.Carrier (L m) = θ m.val)
      (σ : SmoothRep.{0,u,v} ℂ M) (τ : SmoothRep.{0,u,w} ℂ (B.Levi F.Carrier))
      (f : σ →ₗ[ℂ] τ), Function.Surjective f →
    (∀ m x, f (σ.representation m x) = τ.representation (L m) (f x)) →
    ∃ g : ((normalizedInductionFunctor d hu).obj σ).representation.IntertwiningMap
      (((D.normalizedOppositeParabolicInductionFunctor B).obj τ).representation.comp θ.toMonoidHom),
      Function.Surjective g := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  intro θ L hP hU hL σ τ f hf h
  let A := SmoothRep.pullback L.symm σ
  let φ : A.representation.IntertwiningMap τ.representation :=
    { toLinearMap := f
      isIntertwining' := fun m => LinearMap.ext fun x => by
        change f (σ.representation (L.symm m) x) = τ.representation m (f x)
        rw [h, L.apply_symm_apply] }
  let E := lowerInductionEquiv d hu B D θ L hP hU hL σ
  let ψ := SmoothRep.pullbackMap θ (D.normalizedOppositeParabolicInducedMap B φ)
  refine ⟨ψ.comp E.toIntertwiningMap, ?_⟩
  exact (D.normalizedOppositeParabolicInducedMap_surjective B A.isSmooth τ.isSmooth φ hf).comp
    E.surjective

end Langlands.Aubert.General.RationalPointFamily.GL
