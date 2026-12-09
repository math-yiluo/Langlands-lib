import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedCoefficientIntegralLanding

/-! # Induction in stages for block coefficient embeddings -/

noncomputable section

open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Geometric LeviTensor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

variable (π : Blocks F B) (C : BlockRefinement B) (δ : ∀ i, Blocks F (C i))
  (v : ∀ i, Fin (C i).length → ℝ)
  (E : ∀ i, (π i).KFinite →ₗ[ℂ] inducedKFinite (δ i) (fun j => (v i j : ℂ)))
  (hE : ∀ i, E i ∈ HarishChandraPair.coefficientIntertwiners
    (π i).gkRep (π i).gkLie (inducedRep (δ i) fun j => (v i j : ℂ))
    (inducedLie (δ i) fun j => (v i j : ℂ)))
  (κ : CompactFactor F N)

local notation "T" s:max => refinementForwardTransferData π C δ v s E hE
local notation "D" => B.flatten C
local notation "L₀" =>
  (fun i => extendLinear (Block.KFinite (π i))
    (LinearMap.comp (Submodule.subtype (inducedKFinite (δ i) (fun j => (v i j : ℂ)))) (E i)))

/-- Induce the block maps to the flattened parabolic. -/
def refinementCoefficientMap (s : Fin B.length → ℂ) :
    InducedMap π s (flattenedBlocks (S := C) δ) (refinedParameter B C v s) :=
  (T s).inducedMap κ le_rfl fun _ hf => ((T s).transfer_mem_flattenedInduced C δ v κ hf).1

theorem refinementCoefficientMap_apply_coe (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
    ((refinementCoefficientMap π C δ v E hE κ s).1 f).val = (T s).transfer κ f :=
  rfl

/-- Induction in stages preserves injectivity of the block maps. -/
theorem refinementCoefficientMap_injective (s : Fin B.length → ℂ)
    (hinj : ∀ i, Function.Injective (E i)) :
    Function.Injective (refinementCoefficientMap π C δ v E hE κ s).1 := by
  intro f g h
  apply Subtype.ext
  exact (T s).transfer_injOn κ (refinementForwardTransferData_L_injOn π C δ v E hE s hinj)
    f.2 g.2 (congrArg Subtype.val h)

private def flattenedTransferChart
    (L : ∀ i : Fin B.length, (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (GeneralLinear (B.size i) F → ℂ)) : CompactChart F B →ₗ[ℂ] CompactChart F D :=
  transferChart L
    (fun m i => (C i).leviEmbedding F (flattenedLeviProductEquiv F B C m i))
    (fun m => (∏ i, inducingCharacter (C i) (fun j => (v i j : ℂ))
      (flattenedLeviProductEquiv F B C m i))⁻¹)

/-- The chart map transfers the block constituents and restricts to the nested Levi,
with the inverse product of the inner inducing characters. -/
def refinementCoefficientChart : CompactChart F B →ₗ[ℂ] CompactChart F D :=
  flattenedTransferChart C v L₀

set_option maxHeartbeats 130000 in
private theorem slice_flatten_transfer {s : Fin B.length → ℂ}
    {V : ∀ i : Fin B.length, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}
    (U : TransferData F B s V) {f : GeneralLinear N F → ℂ} (hf : f ∈ U.S)
    (k : unitaryCompact F N) (m : (D).Levi F) :
    slice D (refinedParameter B C v s) (U.transfer κ f) k m =
      flattenedTransferChart C v U.L (fun k => slice B s f k) k m := by
  rw [slice_flatten B C s v, U.slice_transfer_of_mem κ hf k.2]
  rfl

private theorem compactRestriction_slice_of_coe_eq {A : BlockShape N} {α : Blocks F A}
    {a : Fin A.length → ℂ} {u : inducedKFinite α a} {f : GeneralLinear N F → ℂ}
    (hu : u.val = f) (k : unitaryCompact F N) (m : A.Levi F) :
    compactRestriction u k m = slice A a f k m := by
  cases hu
  rfl

private theorem compactRestriction_transfer {s : Fin B.length → ℂ}
    {V : ∀ i : Fin B.length, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}
    (U : TransferData F B s V)
    (M : InducedMap π s (flattenedBlocks (S := C) δ) (refinedParameter B C v s))
    (f : inducedKFinite π s) (hf : f.val ∈ U.S) (hM : (M.1 f).val = U.transfer κ f)
    {L : ∀ i : Fin B.length, (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ)}
    (hL : U.L = L) :
    compactRestriction (M.1 f) = flattenedTransferChart C v L (compactRestriction f) := by
  cases hL
  funext k m
  exact (compactRestriction_slice_of_coe_eq hM k m).trans
    (slice_flatten_transfer C v κ U hf k m)

private theorem mem_refinementForwardSource (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
    f.val ∈ (T s).S :=
  f.2

private theorem refinementForward_coefficientMap_eq (s : Fin B.length → ℂ) :
    (T s).L = L₀ :=
  rfl

set_option maxHeartbeats 450000 in
/-- One compact chart map works for every outer parameter. -/
theorem compactRestriction_refinementCoefficientMap (s : Fin B.length → ℂ)
    (f : inducedKFinite π s) :
    compactRestriction ((refinementCoefficientMap π C δ v E hE κ s).1 f) =
      refinementCoefficientChart π C δ v E (compactRestriction f) :=
  compactRestriction_transfer π C δ v κ (T s) (refinementCoefficientMap π C δ v E hE κ s)
    f (mem_refinementForwardSource π C δ v E hE s f)
    (refinementCoefficientMap_apply_coe π C δ v E hE κ s f)
    (refinementForward_coefficientMap_eq π C δ v E hE s)

set_option maxHeartbeats 450000 in
/-- Reidentifying the flattened target preserves the coefficient maps as scalar-function
maps and transports the common compact chart. -/
theorem exists_refinementCoefficientMaps_of_eq
    {I : Type} (a : I → Fin B.length → ℂ) {A : BlockShape N} {α : Blocks F A}
    {r : I → Fin A.length → ℂ}
    (hA : D = A) (hα : HEq (flattenedBlocks (S := C) δ) α)
    (hr : ∀ i, HEq (refinedParameter B C v (a i)) (r i))
    (hinj : ∀ i, Function.Injective (E i)) :
    ∃ (M : ∀ i, InducedMap π (a i) α (r i)) (chart : CompactChart F B →ₗ[ℂ] CompactChart F A),
      (∀ i, Function.Injective (M i).1) ∧
      (∀ i f, compactRestriction ((M i).1 f) = chart (compactRestriction f)) ∧
      (∀ i f, ((M i).1 f).val = (T (a i)).transfer κ f) := by
  cases hA
  cases hα
  have hEq : (fun i => refinedParameter B C v (a i)) = r :=
    funext fun i => eq_of_heq (hr i)
  subst r
  exact ⟨fun i => refinementCoefficientMap π C δ v E hE κ (a i),
    refinementCoefficientChart π C δ v E,
    fun i => refinementCoefficientMap_injective π C δ v E hE κ (a i) hinj,
    fun i => compactRestriction_refinementCoefficientMap π C δ v E hE κ (a i),
    fun i => refinementCoefficientMap_apply_coe π C δ v E hE κ (a i)⟩

end Langlands.NormalizedIntertwining.Archimedean
