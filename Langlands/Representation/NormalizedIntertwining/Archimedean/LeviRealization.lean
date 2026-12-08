import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTensorForm
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviSliceSpan
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.StageDerivative
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviConjugationMeasure
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockUniformGrowth

/-! # Smooth realizations of the block Levi module and their induced transports -/

noncomputable section

open scoped Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear BlockUniformGrowth Stages

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- The algebraic tensor product of the compact-finite block modules. -/
abbrev LeviCoefficients (π : Blocks F B) := ⨂[ℂ] i, (π i).KFinite

/-- A linear realization is smooth and commutes with the compact Levi action and with
right differentiation in each block. The derivative law is written on pure tensors. -/
def IsLeviRealization {π : Blocks F B} (ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)) : Prop :=
  (∀ v, IsLeviSmooth B (ρ v)) ∧
  (∀ (q : ∀ i, Matrix.unitaryGroup (Fin (B.size i)) F) v m,
    ρ (PiTensorProduct.map (fun i => (π i).gkRep (q i)) v) m =
      ρ v (m * fun i => Unitary.toUnits (q i))) ∧
  (∀ (i : Fin B.length) X (v : ∀ j, (π j).KFinite) (m : B.Levi F),
    ρ (PiTensorProduct.tprod ℂ (Function.update v i (blockDerivative (π i) X (v i)))) m =
      rightDerivative (matrixModel F (B.size i)) X
        (fun a => ρ (PiTensorProduct.tprod ℂ v) (Function.update m i a)) (m i))

variable (π : Blocks F B)

/-- A linear inverse to `leviTensorMap` on its image. -/
private def tensorCoordinates : (B.Levi F → ℂ) →ₗ[ℂ] LeviCoefficients π :=
  LinearMap.leftInverse (K := ℂ) (V := LeviCoefficients π) (V' := B.Levi F → ℂ) (leviTensorMap π)

private theorem tensorCoordinates_leftInverse (v : LeviCoefficients π) :
    tensorCoordinates π (leviTensorMap π v) = v :=
  LinearMap.leftInverse_apply_of_inj (K := ℂ) (V := LeviCoefficients π) (V' := B.Levi F → ℂ)
    (LinearMap.ker_eq_bot.mpr (leviTensorMap_injective π)) v

variable {π}

/-- The tensor represented by the slice of a compact-finite section at a unitary point. -/
def leviTensorSlice (s : Fin B.length → ℂ) (k : unitaryCompact F N) :
    inducedKFinite π s →ₗ[ℂ] LeviCoefficients π :=
  (tensorCoordinates π).comp ((sliceMap B s k).comp (inducedKFinite π s).subtype)

@[simp] theorem leviTensorMap_leviTensorSlice {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (k : unitaryCompact F N) :
    leviTensorMap π (leviTensorSlice s k f) = slice B s (↑f : Langlands.GeneralLinear N F → ℂ) k := by
  have h := slice_mem_kFiniteLeviProduct f k
  rw [← range_leviTensorMap] at h
  obtain ⟨v, hv⟩ := h
  change leviTensorMap π (tensorCoordinates π (slice B s (↑f : Langlands.GeneralLinear N F → ℂ) k)) = _
  rw [← hv, tensorCoordinates_leftInverse]

variable (π) in
/-- The product realization intertwines the action of the compact Levi. -/
theorem leviTensorMap_compact (q : ∀ i, Matrix.unitaryGroup (Fin (B.size i)) F)
    (v : LeviCoefficients π) (m : B.Levi F) :
    leviTensorMap π (PiTensorProduct.map (fun i => (π i).gkRep (q i)) v) m =
      leviTensorMap π v (m * fun i => Unitary.toUnits (q i)) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, PiTensorProduct.map_tprod, leviTensorMap_tprod, Pi.smul_apply,
      kFiniteProduct, Pi.mul_apply]
    rfl
  | add v w hv hw => simp only [map_add, Pi.add_apply, hv, hw]

variable (π) in
/-- The product realization is smooth on the block Levi. -/
theorem isLeviSmooth_leviTensorMap (v : LeviCoefficients π) :
    IsLeviSmooth B (leviTensorMap π v) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul, leviTensorMap_tprod]
    exact (isLeviSmooth_prod B _ fun i => (π i).smooth _ (mem_space (π i) (v i))).smul c
  | add v w hv hw => rw [map_add]; exact hv.add hw

private theorem partial_kFiniteProduct (v : ∀ j, (π j).KFinite) (m : B.Levi F)
    (i : Fin B.length) (a : Langlands.GeneralLinear (B.size i) F) :
    kFiniteProduct π v (Function.update m i a) =
      (∏ j ∈ Finset.univ.erase i, (v j : _ → ℂ) (m j)) * (v i : _ → ℂ) a := by
  unfold kFiniteProduct
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  refine congrArg (· * (v i : _ → ℂ) a) (Finset.prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The faithful product realization satisfies the smooth compact and derivative laws. -/
theorem isLeviRealization_leviTensorMap (π : Blocks F B) : IsLeviRealization (leviTensorMap π) := by
  refine ⟨isLeviSmooth_leviTensorMap π, leviTensorMap_compact π, fun i X v m => ?_⟩
  simp only [leviTensorMap_tprod, partial_kFiniteProduct]
  have hv : ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (v i : _ → ℂ) :=
    (π i).smooth _ (mem_space (π i) (v i))
  rw [show (fun a : Langlands.GeneralLinear (B.size i) F =>
      (∏ j ∈ Finset.univ.erase i, (v j : _ → ℂ) (m j)) * (v i : _ → ℂ) a) =
      (∏ j ∈ Finset.univ.erase i, (v j : _ → ℂ) (m j)) • (v i : _ → ℂ) from rfl,
    rightDerivative_smul hv]
  unfold kFiniteProduct
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  simp only [Pi.smul_apply, smul_eq_mul, blockDerivative_apply_coe]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Compact induction in the new realization. Its restriction to the compact picture
is obtained by applying `ρ` to the tensor determined by each slice. -/
def transportRealization (s : Fin B.length → ℂ)
    (ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)) :
    inducedKFinite π s →ₗ[ℂ] (Langlands.GeneralLinear N F → ℂ) :=
  (stageMap B s (ρ.comp (tensorCoordinates π))).comp (inducedKFinite π s).subtype

variable {s : Fin B.length → ℂ} {ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)}

private theorem transport_sliceEquivariant (hρ : IsLeviRealization ρ) (f : inducedKFinite π s) :
    IsSliceEquivariant B s (ρ.comp (tensorCoordinates π)) (↑f : Langlands.GeneralLinear N F → ℂ) := by
  intro k hk q hq
  let q' (i : Fin B.length) := compactToUnitary (⟨q i, hq i⟩ : unitaryCompact F (B.size i))
  have hq' : (fun i => Unitary.toUnits (q' i)) = q :=
    funext fun _ => toUnits_compactToUnitary _
  let v := leviTensorSlice s (⟨k, hk⟩ : unitaryCompact F N) f
  have hv : leviTensorMap π v = slice B s (↑f : Langlands.GeneralLinear N F → ℂ) k :=
    leviTensorMap_leviTensorSlice f _
  have h := funext (leviTensorMap_compact π q' v)
  rw [hq', hv] at h
  rw [← h, ← hv]
  simp only [LinearMap.comp_apply, tensorCoordinates_leftInverse]
  simpa only [hq'] using funext (hρ.2.1 q' v)

/-- Evaluation in any parabolic–unitary factorization. -/
theorem transportRealization_parabolic (hρ : IsLeviRealization ρ) (f : inducedKFinite π s)
    (p : B.parabolic F) (k : unitaryCompact F N) :
    transportRealization s ρ f (p.val * k.val) =
      inducingCharacter B s (B.leviProjection F p) *
        ρ (leviTensorSlice s k f) (B.leviProjection F p) :=
  stageMap_apply (transport_sliceEquivariant hρ f) p k.2

/-- In parabolic–unitary coordinates, normalized slicing is right translation of the
realized compact slice, with the inducing character of the parabolic factor. -/
theorem slice_transportRealization_parabolic (hρ : IsLeviRealization ρ) (f : inducedKFinite π s)
    (p : B.parabolic F) (k : unitaryCompact F N) (m : B.Levi F) :
    slice B s (transportRealization s ρ f) (p.val * k.val) m =
      inducingCharacter B s (B.leviProjection F p) *
        ρ (leviTensorSlice s k f) (m * B.leviProjection F p) := by
  rw [slice, ← mul_assoc (B.leviEmbedding F m)]
  rw [← B.leviInParabolic_val F m, ← Subgroup.coe_mul, transportRealization_parabolic hρ,
    map_mul, B.leviProjection_section, Stages.inducingCharacter_mul,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul]

/-- The transported function is left invariant by the unipotent radical. -/
theorem transportRealization_unipotent (hρ : IsLeviRealization ρ) (f : inducedKFinite π s)
    {u : Langlands.GeneralLinear N F} (hu : u ∈ B.unipotentSubgroup F)
    (g : Langlands.GeneralLinear N F) :
    transportRealization s ρ f (u * g) = transportRealization s ρ f g := by
  obtain ⟨p, hp, rfl⟩ := hu
  let q := iwasawaParabolic B g
  let k := iwasawaCompact B g
  have hg : g = q.val * k.val := iwasawa_eq B g
  have hp' : B.leviProjection F p = 1 := hp
  rw [hg, ← mul_assoc]
  change transportRealization s ρ f ((p.val * q.val) * k.val) = _
  rw [← Subgroup.coe_mul, transportRealization_parabolic hρ,
    transportRealization_parabolic hρ, map_mul, hp', one_mul]

/-- The transport in the product realization is the original section. -/
theorem transportRealization_leviTensorMap (f : inducedKFinite π s) :
    transportRealization s (leviTensorMap π) f = (↑f : Langlands.GeneralLinear N F → ℂ) := by
  funext g
  let p := iwasawaParabolic B g
  let k := iwasawaCompact B g
  have hg : g = p.val * k.val := iwasawa_eq B g
  rw [hg, transportRealization_parabolic (isLeviRealization_leviTensorMap π),
    leviTensorMap_leviTensorSlice]
  obtain ⟨u, hu, hp⟩ := LeviTensor.eq_unipotent_mul_leviEmbedding p
  have hleft := (f.2.1.2 []).1 u hu (B.leviEmbedding F (B.leviProjection F p) * k.val)
  change (↑f : Langlands.GeneralLinear N F → ℂ)
    (u * (B.leviEmbedding F (B.leviProjection F p) * k.val)) = _ at hleft
  rw [hp, mul_assoc, hleft]
  simp only [slice, ← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero s _), one_mul,
    iteratedRightDerivative, List.foldr_nil]

/-- The parabolic–unitary slice formula in the original product realization. -/
theorem slice_parabolic (f : inducedKFinite π s) (p : B.parabolic F)
    (k : unitaryCompact F N) (m : B.Levi F) :
    slice B s (↑f : Langlands.GeneralLinear N F → ℂ) (p.val * k.val) m =
      inducingCharacter B s (B.leviProjection F p) *
        leviTensorMap π (leviTensorSlice s k f) (m * B.leviProjection F p) := by
  simpa only [transportRealization_leviTensorMap] using
    slice_transportRealization_parabolic (isLeviRealization_leviTensorMap π) f p k m

/-- The transported function is smooth, by finite-dimensionality of the compact slice span
and smooth local Iwasawa factorization. -/
theorem contMDiff_transportRealization (hρ : IsLeviRealization ρ) (f : inducedKFinite π s) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (transportRealization s ρ f) := by
  let W := sliceSpan B s (↑f : Langlands.GeneralLinear N F → ℂ)
  let : FiniteDimensional ℂ W := finiteDimensional_sliceSpan s f.2.2
  exact contMDiff_stageMap (transport_sliceEquivariant hρ f) f.2.1.1 W
    (fun _ hk => slice_mem_sliceSpan s _ hk)
    (fun w _ => (isLeviSmooth_inducingCharacter B s).mul (hρ.1 (tensorCoordinates π w)))

/-- Right translation by the ambient compact group commutes with transport. -/
theorem transportRealization_inducedRep (hρ : IsLeviRealization ρ) (f : inducedKFinite π s)
    (k : unitaryCompact F N) (g : Langlands.GeneralLinear N F) :
    transportRealization s ρ (inducedRep π s (compactToUnitary k) f) g =
      transportRealization s ρ f (g * k.val) := by
  have h := stageMap_mul_compact (transport_sliceEquivariant hρ f) g k.2
  have he : (↑(inducedRep π s (compactToUnitary k) f) : Langlands.GeneralLinear N F → ℂ) =
      fun x => (↑f : Langlands.GeneralLinear N F → ℂ) (x * k.val) := by
    simp only [inducedRep, kFiniteRep_apply_coe, toUnits_compactToUnitary]
    rfl
  simpa only [transportRealization, LinearMap.comp_apply, Submodule.subtype_apply, he] using h.symm

variable (B)

/-- The reindexing of Levi tuples induced by the Weyl representative. -/
def reindexLevi (σ : Equiv.Perm (Fin B.length)) :
    B.Levi F ≃* (permutedShape B σ).Levi F :=
  { Equiv.piCongrLeft' (fun i => Langlands.GeneralLinear (B.size i) F) σ with
    map_mul' := fun _ _ => rfl }

@[simp] theorem reindexLevi_apply (σ : Equiv.Perm (Fin B.length)) (m : B.Levi F)
    (i : Fin B.length) : reindexLevi B σ m i = m (σ⁻¹ i) := rfl

/-- The matrix conjugation and tuple descriptions of Levi reindexing agree. -/
theorem weylRepresentative_reindexLevi (σ : Equiv.Perm (Fin B.length)) (m : B.Levi F) :
    weylRepresentative F B σ * B.leviEmbedding F m * (weylRepresentative F B σ)⁻¹ =
      (permutedShape B σ).leviEmbedding F (reindexLevi B σ m) :=
  weylRepresentative_conj_leviEmbedding B σ m

variable {B}

/-- Reindex the tensor and the argument of a realization by the block permutation. -/
def permutedRealization (σ : Equiv.Perm (Fin B.length))
    (ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)) :
    LeviCoefficients (permutedBlocks σ π) →ₗ[ℂ] ((permutedShape B σ).Levi F → ℂ) :=
  (LinearMap.funLeft ℂ ℂ (reindexLevi B σ).symm).comp
    (ρ.comp (PiTensorProduct.reindex ℂ (fun i => (π i).KFinite) σ).symm.toLinearMap)

@[simp] theorem permutedRealization_apply_reindex (σ : Equiv.Perm (Fin B.length))
    (v : LeviCoefficients π) (m : B.Levi F) :
    permutedRealization σ ρ (PiTensorProduct.reindex ℂ (fun i => (π i).KFinite) σ v)
      (reindexLevi B σ m) = ρ v m := by
  change ρ ((PiTensorProduct.reindex ℂ (fun i => (π i).KFinite) σ).symm
    ((PiTensorProduct.reindex ℂ (fun i => (π i).KFinite) σ) v))
    ((reindexLevi B σ).symm (reindexLevi B σ m)) = _
  rw [LinearEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

/-- Reindexing the product realization gives the product realization of the permuted blocks. -/
@[simp] theorem permutedRealization_leviTensorMap (σ : Equiv.Perm (Fin B.length)) :
    permutedRealization σ (leviTensorMap π) = leviTensorMap (permutedBlocks σ π) := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (PiTensorProduct.reindex ℂ (fun i => (π i).KFinite) σ).surjective w
  funext m'
  obtain ⟨m, rfl⟩ := (reindexLevi B σ).surjective m'
  rw [permutedRealization_apply_reindex]
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, PiTensorProduct.reindex_tprod, leviTensorMap_tprod, Pi.smul_apply]
    congr 1
    let v' : ∀ i, (permutedBlocks σ π i).KFinite := fun i => v (σ⁻¹ i)
    calc
      kFiniteProduct π v m = kFiniteProduct (permutedBlocks σ π) v' (reindexLevi B σ m) := by
        let u (i : Fin B.length) : ℂ := (v i : Langlands.GeneralLinear (B.size i) F → ℂ) (m i)
        change (∏ i, u i) = ∏ i, u (σ⁻¹ i)
        exact (Fintype.prod_equiv σ.symm (fun i => u (σ⁻¹ i)) u (fun _ => rfl)).symm
      _ = _ := (congrFun (leviTensorMap_tprod (permutedBlocks σ π) v') _).symm
  | add v w hv hw => simp only [map_add, Pi.add_apply, hv, hw]

end Langlands.NormalizedIntertwining.Archimedean
