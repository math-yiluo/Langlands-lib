import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedSliceTensor
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviMajorantBound
import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite

/-! # Induction in stages for compact-finite functions -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric Langlands.Archimedean LeviTensor
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private def transferDataOfBlockMap {A : BlockShape N} {α : Blocks F A}
    {a : Fin A.length → ℂ} {s : Fin B.length → ℂ}
    (U V : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ))
    (hU : ∀ i, ∀ h ∈ U i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ h)
    (hV : ∀ i, ∀ h ∈ V i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ h)
    (hUK : ∀ i k, k ∈ unitaryCompact F (B.size i) → ∀ h ∈ U i,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) k h ∈ U i)
    (hVK : ∀ i k, k ∈ unitaryCompact F (B.size i) → ∀ h ∈ V i,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) k h ∈ V i)
    (hUX : ∀ i X, ∀ h ∈ U i, rightDerivative (matrixModel F (B.size i)) X h ∈ U i)
    (hVX : ∀ i X, ∀ h ∈ V i, rightDerivative (matrixModel F (B.size i)) X h ∈ V i)
    (E : ∀ i, kFiniteFunctions (U i) (unitaryCompact F (B.size i)) →ₗ[ℂ]
      kFiniteFunctions (V i) (unitaryCompact F (B.size i)))
    (hE : ∀ i, E i ∈ HarishChandraPair.coefficientIntertwiners
      (kFiniteRep (U i) (hUK i)) (kFiniteLie (U i) (hU i) (hUK i) (hUX i))
      (kFiniteRep (V i) (hVK i)) (kFiniteLie (V i) (hV i) (hVK i) (hVX i)))
    (hinv : ∀ h ∈ inducedKFinite α a, ∀ u ∈ B.unipotentSubgroup F, ∀ g, h (u * g) = h g)
    (hslice : ∀ h ∈ inducedKFinite α a, slice B s h 1 ∈
      leviSpan (fun i => kFiniteFunctions (U i) (unitaryCompact F (B.size i)))) :
    TransferData F B s (fun i => kFiniteFunctions (V i) (unitaryCompact F (B.size i))) where
  S := inducedKFinite α a
  U i := kFiniteFunctions (U i) (unitaryCompact F (B.size i))
  L i := extendLinear _ ((kFiniteFunctions (V i) (unitaryCompact F (B.size i))).subtype.comp (E i))
  smooth _ hh := hh.1.1
  translate _ hh _ hk := rightTranslation_mem_kFiniteFunctions _ _
    (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k) hh hk
  derivative _ hh X := rightDerivative_mem_inducedKFinite hh X
  invariant := hinv
  finite _ hh := (mem_kFiniteVectors_iff _ _ _).mp hh.2
  slice_mem := hslice
  smooth_U i h hh := hU i h hh.1
  smooth_V i h hh := hV i h hh.1
  mem_L i h hh := by
    rw [extendLinear_apply_of_mem _ _ hh]
    exact (E i ⟨h, hh⟩).2
  translate_L i h hh k hk := by
    let q : Matrix.unitaryGroup (Fin (B.size i)) F := ⟨k, hk⟩
    have hq : (Unitary.toUnits q : Langlands.GeneralLinear (B.size i) F) = k := Units.ext rfl
    have he := (HarishChandraPair.mem_coefficientIntertwiners.mp (hE i)).1 q ⟨h, hh⟩
    have he' := congrArg Subtype.val he
    change (↑(E i (kFiniteRep (U i) (hUK i) q ⟨h, hh⟩)) :
      Langlands.GeneralLinear (B.size i) F → ℂ) =
      ↑(kFiniteRep (V i) (hVK i) q (E i ⟨h, hh⟩)) at he'
    rw [kFiniteRep_apply_coe, hq] at he'
    have ht : (fun t => h (t * k)) ∈ kFiniteFunctions (U i) (unitaryCompact F (B.size i)) :=
      rightTranslation_mem_kFiniteFunctions _ _ (hUK i) hh hk
    have hrep : kFiniteRep (U i) (hUK i) q ⟨h, hh⟩ = ⟨_, ht⟩ := by
      apply Subtype.ext
      rw [kFiniteRep_apply_coe, hq]
      rfl
    rw [hrep] at he'
    rw [extendLinear_apply_of_mem _ _ ht, extendLinear_apply_of_mem _ _ hh]
    exact he'
  derivative_L i h hh X := by
    have he := (HarishChandraPair.mem_coefficientIntertwiners.mp (hE i)).2 (1 ⊗ₜ X) ⟨h, hh⟩
    have he' := congrArg Subtype.val he
    change (↑(E i (kFiniteLie (U i) (hU i) (hUK i) (hUX i) (1 ⊗ₜ X) ⟨h, hh⟩)) :
      Langlands.GeneralLinear (B.size i) F → ℂ) =
      ↑(kFiniteLie (V i) (hV i) (hVK i) (hVX i) (1 ⊗ₜ X) (E i ⟨h, hh⟩)) at he'
    rw [kFiniteLie_one_tmul_apply_coe] at he'
    have ht : rightDerivative (matrixModel F (B.size i)) X h ∈
        kFiniteFunctions (U i) (unitaryCompact F (B.size i)) :=
      ⟨hUX i X h hh.1, rightDerivative_mem_kFiniteVectors _ _ (hU i) (hUK i) hh X⟩
    have hlie : kFiniteLie (U i) (hU i) (hUK i) (hUX i) (1 ⊗ₜ X) ⟨h, hh⟩ = ⟨_, ht⟩ :=
      Subtype.ext (kFiniteLie_one_tmul_apply_coe _ _ _ _ X ⟨h, hh⟩)
    rw [hlie] at he'
    rw [extendLinear_apply_of_mem _ _ ht, extendLinear_apply_of_mem _ _ hh]
    exact he'

variable (π : Blocks F B) (C : BlockRefinement B) (δ : ∀ i, Blocks F (C i))
  (v : ∀ i, Fin (C i).length → ℝ)
  (E : ∀ i, (π i).KFinite ≃ₗ[ℂ] inducedKFinite (δ i) (fun j => (v i j : ℂ)))
  (hE : ∀ i, (E i).toLinearMap ∈ HarishChandraPair.coefficientIntertwiners
    (π i).gkRep (π i).gkLie (inducedRep (δ i) fun j => (v i j : ℂ))
    (inducedLie (δ i) fun j => (v i j : ℂ)))
  (s : Fin B.length → ℂ)

/-- Forward transfer data for blockwise maps into the inner inductions. -/
def refinementForwardTransferData
    (M : ∀ i, (π i).KFinite →ₗ[ℂ] inducedKFinite (δ i) (fun j => (v i j : ℂ)))
    (hM : ∀ i, M i ∈ HarishChandraPair.coefficientIntertwiners
      (π i).gkRep (π i).gkLie (inducedRep (δ i) fun j => (v i j : ℂ))
      (inducedLie (δ i) fun j => (v i j : ℂ))) :
    TransferData F B s (fun i => inducedKFinite (δ i) (fun j => (v i j : ℂ))) :=
  transferDataOfBlockMap (α := π) (a := s)
    (fun i => (π i).space) (fun i => inducedSpace (δ i) (fun j => (v i j : ℂ)))
    (fun i => (π i).smooth) (fun _ _ hh => hh.1)
    (fun i k _ => (π i).translate k) (fun _ k _ _ hh => rightTranslation_mem_inducedSpace hh k)
    (fun i => (π i).derivative) (fun _ X _ hh => rightDerivative_mem_inducedSpace hh X)
    M hM (fun _ hh => (hh.1.2 []).1) (fun h hh => by
      have hle : kFiniteLeviProduct π ≤ leviSpan (fun i => (π i).KFinite) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨w, rfl⟩
        exact prodFun_mem_leviSpan (fun i => (w i).2)
      exact hle (slice_mem_kFiniteLeviProduct (⟨h, hh⟩ : inducedKFinite π s) 1))

/-- On a compact-finite block vector the coefficient map is the given linear map. -/
theorem refinementForwardTransferData_L_apply
    (M : ∀ i, (π i).KFinite →ₗ[ℂ] inducedKFinite (δ i) (fun j => (v i j : ℂ)))
    (hM : ∀ i, M i ∈ HarishChandraPair.coefficientIntertwiners
      (π i).gkRep (π i).gkLie (inducedRep (δ i) fun j => (v i j : ℂ))
      (inducedLie (δ i) fun j => (v i j : ℂ)))
    (i : Fin B.length) (u : (π i).KFinite) :
    (refinementForwardTransferData π C δ v s M hM).L i u.val = (M i u).val := by
  change extendLinear _ _ u.val = _
  exact extendLinear_apply _ _ u

/-- Forward transfer data for blockwise equivalences. -/
def refinementForwardData :
    TransferData F B s (fun i => inducedKFinite (δ i) (fun j => (v i j : ℂ))) :=
  refinementForwardTransferData π C δ v s (fun i => (E i).toLinearMap) hE

/-- Transfer data from the refined model back into the coarse block spaces. -/
def refinementBackwardData (κᵢ : ∀ i, CompactFactor F (B.size i)) :
    TransferData F B s (fun i => (π i).KFinite) :=
  transferDataOfBlockMap (α := flattenedBlocks (S := C) δ) (a := refinedParameter B C v s)
    (fun i => inducedSpace (δ i) (fun j => (v i j : ℂ))) (fun i => (π i).space)
    (fun _ _ hh => hh.1) (fun i => (π i).smooth)
    (fun _ k _ _ hh => rightTranslation_mem_inducedSpace hh k) (fun i k _ => (π i).translate k)
    (fun _ X _ hh => rightDerivative_mem_inducedSpace hh X) (fun i => (π i).derivative)
    (fun i => (E i).symm.toLinearMap) (fun i => symm_mem_coefficientIntertwiners (E i) (hE i))
    (fun _ hh u hu g => (hh.1.2 []).1 u (unipotentSubgroup_le_flatten B C hu) g)
    (fun _ hh => slice_outer_mem_leviSpan C δ v κᵢ s hh)

variable (κ : CompactFactor F N) (κᵢ : ∀ i, CompactFactor F (B.size i))

set_option maxHeartbeats 800000 in
/-- The two transfers give the induction-in-stages isomorphism on compact-finite functions. -/
def refinementEquiv :
    inducedKFinite π s ≃ₗ[ℂ] inducedKFinite (flattenedBlocks (S := C) δ) (refinedParameter B C v s) := by
  let D₁ := refinementForwardData π C δ v E hE s
  let D₂ := refinementBackwardData π C δ v E hE s κᵢ
  refine restrictEquiv (D₁.transfer κ) (D₂.transfer κ)
    (fun _ hh => D₁.transfer_mem_flattenedInduced C δ v κ hh)
    (fun _ hh => D₂.transfer_mem_inducedKFinite κ hh) ?_ ?_
  · intro f hf
    apply D₁.transfer_transfer κ D₂ _ hf
    intro i p hp
    change p ∈ (π i).KFinite at hp
    change extendLinear _ _ (extendLinear (π i).KFinite _ p) = p
    rw [extendLinear_apply_of_mem _ _ hp]
    change extendLinear _ _ ((E i ⟨p, hp⟩).val) = p
    rw [extendLinear_apply _ _ (E i ⟨p, hp⟩)]
    exact congrArg Subtype.val ((E i).symm_apply_apply ⟨p, hp⟩)
  · intro f hf
    apply D₂.transfer_transfer κ D₁ _ hf
    intro i p hp
    change p ∈ inducedKFinite (δ i) (fun j => (v i j : ℂ)) at hp
    change extendLinear _ _ (extendLinear (inducedKFinite (δ i) (fun j => (v i j : ℂ))) _ p) = p
    rw [extendLinear_apply_of_mem _ _ hp]
    change extendLinear _ _ (((E i).symm ⟨p, hp⟩).val) = p
    rw [extendLinear_apply _ _ ((E i).symm ⟨p, hp⟩)]
    exact congrArg Subtype.val ((E i).apply_symm_apply ⟨p, hp⟩)

theorem refinementEquiv_apply_coe (f : inducedKFinite π s) :
    (refinementEquiv π C δ v E hE s κ κᵢ f).val =
      (refinementForwardData π C δ v E hE s).transfer κ f := rfl

set_option maxHeartbeats 800000 in
/-- The refinement equivalence on compact restrictions depends only on the block
equivalences and the inner exponents. -/
theorem refinementEquiv_compactRestriction_eq (s' : Fin B.length → ℂ)
    (f : inducedKFinite π s) (f' : inducedKFinite π s')
    (h : compactRestriction f = compactRestriction f') :
    compactRestriction (refinementEquiv π C δ v E hE s κ κᵢ f) =
      compactRestriction (refinementEquiv π C δ v E hE s' κ κᵢ f') := by
  let D := refinementForwardData π C δ v E hE s
  let D' := refinementForwardData π C δ v E hE s'
  funext k m
  change slice (B.flatten C) (refinedParameter B C v s) (D.transfer κ f) k m =
    slice (B.flatten C) (refinedParameter B C v s') (D'.transfer κ f') k m
  rw [slice_flatten, slice_flatten, D.slice_transfer_of_mem κ f.2 k.2,
    D'.slice_transfer_of_mem κ f'.2 k.2]
  have hk : slice B s f.val k.val = slice B s' f'.val k.val := congrFun h k
  have hL : D.L = D'.L := rfl
  rw [hk, hL]

/-- The induction-in-stages isomorphism intertwines the compact and Lie algebra actions. -/
theorem refinementEquiv_mem_coefficientIntertwiners :
    (refinementEquiv π C δ v E hE s κ κᵢ).toLinearMap ∈
      HarishChandraPair.coefficientIntertwiners (inducedRep π s) (inducedLie π s)
        (inducedRep (flattenedBlocks (S := C) δ) (refinedParameter B C v s))
        (inducedLie (flattenedBlocks (S := C) δ) (refinedParameter B C v s)) := by
  let D := refinementForwardData π C δ v E hE s
  change (D.transfer κ).restrict
    (fun _ hh => D.transfer_mem_flattenedInduced C δ v κ hh) ∈ _
  exact restrict_mem_coefficientIntertwiners
    (V₁ := inducedSpace π s)
    (V₂ := inducedSpace (flattenedBlocks (S := C) δ) (refinedParameter B C v s))
    (fun _ hf => hf.1) (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
    (fun X _ hf => rightDerivative_mem_inducedSpace hf X)
    (fun _ hf => hf.1) (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
    (fun X _ hf => rightDerivative_mem_inducedSpace hf X) _
    (fun _ hh => D.transfer_mem_flattenedInduced C δ v κ hh)
    (fun f hf k hk => D.transfer_rightTranslation κ hf hk)
    (fun f hf X => (D.transfer_rightDerivative κ hf X).symm)

end Langlands.NormalizedIntertwining.Archimedean
