import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv

/-!
# Coefficient embeddings in the scalar model of induction

A transfer given by injective coefficient maps is injective on its source.
When the transfer lands in another induction, its compact chart is computed
by restricting the transferred Levi slices and applying the ratio of
inducing characters.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.LeviTensor

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B C : BlockShape N}
  {s : Fin B.length → ℂ}
  {V : ∀ i, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}
  (D : TransferData F B s V) (κ : CompactFactor F N)

/-- Injectivity of the block maps implies injectivity of the transfer. -/
theorem TransferData.transfer_injOn
    (hL : ∀ i, Set.InjOn (D.L i) (D.U i : Set (GeneralLinear (B.size i) F → ℂ))) :
    Set.InjOn (D.transfer κ) (D.S : Set (GeneralLinear N F → ℂ)) := by
  have hleft (i : Fin B.length) :
      ∃ L' : (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] D.U i,
        L'.comp ((D.L i).comp (D.U i).subtype) = LinearMap.id := by
    refine LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr ?_)
    intro x y hxy
    exact Subtype.ext (hL i x.2 y.2 hxy)
  choose L' hL' using hleft
  let R (i : Fin B.length) := (D.U i).subtype.comp (L' i)
  have hR : ∀ i, ∀ v ∈ D.U i, R i (D.L i v) = v := by
    intro i v hv
    exact congrArg Subtype.val (LinearMap.congr_fun (hL' i) ⟨v, hv⟩)
  intro f hf g hg hfg
  funext x
  let k := κ.part x
  have hk : k ∈ unitaryCompact F N := κ.part_mem x
  have hs : slice B s f k = slice B s g k := by
    calc
      slice B s f k = tensorOp R (tensorOp D.L (slice B s f k)) :=
        (tensorOp_tensorOp_of_leftInverse hR (D.slice_mem_of_mem_compact hf hk)).symm
      _ = tensorOp R (tensorOp D.L (slice B s g k)) := by
        rw [← D.slice_transfer_of_mem κ hf hk, ← D.slice_transfer_of_mem κ hg hk, hfg]
      _ = slice B s g k :=
        tensorOp_tensorOp_of_leftInverse hR (D.slice_mem_of_mem_compact hg hk)
  rw [← apply_eq_slice_part s κ (D.invariant f hf) x,
    ← apply_eq_slice_part s κ (D.invariant g hg) x, show κ.part x = k from rfl, hs]

/-- A coefficient transfer whose source and target are induced spaces
restricts to an induced `(𝔤, K)`-map. -/
def TransferData.inducedMap
    {π : Blocks F B} {ρ : Blocks F C} {r : Fin C.length → ℂ}
    (hS : inducedKFinite π s ≤ D.S)
    (hV : ∀ f ∈ D.S, D.transfer κ f ∈ inducedSpace ρ r) :
    InducedMap π s ρ r := by
  let hmem (f : GeneralLinear N F → ℂ) (hf : f ∈ inducedKFinite π s) :=
    D.transfer_mem_kFiniteFunctions κ (hS hf) (hV f (hS hf))
  exact ⟨(D.transfer κ).restrict hmem,
    restrict_mem_coefficientIntertwiners (V₁ := inducedSpace π s) (V₂ := inducedSpace ρ r)
      (fun _ hf => hf.1) (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
      (fun X _ hf => rightDerivative_mem_inducedSpace hf X)
      (fun _ hf => hf.1) (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
      (fun X _ hf => rightDerivative_mem_inducedSpace hf X)
      (D.transfer κ) hmem
      (fun f hf _ hk => D.transfer_rightTranslation κ (hS hf) hk)
      (fun f hf X => (D.transfer_rightDerivative κ (hS hf) X).symm)⟩

/-- Restriction of transferred slices to the finer Levi, with the scalar
weight comparing the two inducing characters. -/
def transferChart (L : ∀ i, (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
    (GeneralLinear (B.size i) F → ℂ))
    (lift : C.Levi F → B.Levi F) (weight : C.Levi F → ℂ) :
    CompactChart F B →ₗ[ℂ] CompactChart F C where
  toFun φ k m := weight m * tensorOp L (φ k) (lift m)
  map_add' φ ψ := by
    funext k m
    simp only [Pi.add_apply, map_add, mul_add]
  map_smul' c φ := by
    funext k m
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul]
    ring

/-- The chart formula for transfers with compatible Levi embeddings and
inducing characters. The chart map depends only on the block maps, the
Levi inclusion and the character ratio. -/
theorem TransferData.compactRestriction_inducedMap
    {π : Blocks F B} {ρ : Blocks F C} {r : Fin C.length → ℂ}
    (hS : inducedKFinite π s ≤ D.S)
    (hV : ∀ f ∈ D.S, D.transfer κ f ∈ inducedSpace ρ r)
    (lift : C.Levi F → B.Levi F) (weight : C.Levi F → ℂ)
    (hlift : ∀ m, B.leviEmbedding F (lift m) = C.leviEmbedding F m)
    (hweight : ∀ m, inducingCharacter B s (lift m) = inducingCharacter C r m * weight m)
    (f : inducedKFinite π s) :
    compactRestriction ((D.inducedMap κ hS hV).1 f) =
      transferChart D.L lift weight (compactRestriction f) := by
  funext k m
  change (inducingCharacter C r m)⁻¹ *
      D.transfer κ f (C.leviEmbedding F m * k.val) =
    weight m * tensorOp D.L (slice B s f k.val) (lift m)
  have hslice := congrFun (D.slice_transfer_of_mem κ (hS f.2) k.2) (lift m)
  change (inducingCharacter B s (lift m))⁻¹ *
    D.transfer κ f (B.leviEmbedding F (lift m) * k.val) = _ at hslice
  have hval : D.transfer κ f (B.leviEmbedding F (lift m) * k.val) =
      inducingCharacter B s (lift m) * tensorOp D.L (slice B s f k.val) (lift m) := by
    rw [← hslice, ← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero s _), one_mul]
  rw [← hlift, hval, hweight, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (inducingCharacter_ne_zero r _), one_mul]

end Langlands.NormalizedIntertwining.Archimedean.LeviTensor
