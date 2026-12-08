import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedEmbedding

/-!
# Range of an induced block embedding

The image of the induced embedding into a flattened induction consists of the
functions whose coarse compact slices are products of values in the block
ranges, allowing finite sums of such products.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {S : BlockRefinement B}
  {π : Blocks F B} {δ : ∀ i, Blocks F (S i)} {v : ∀ i, Fin (S i).length → ℝ}

/-- The range of a block embedding, viewed as a space of scalar functions. -/
def refinedBlockFunctionRange (T : ∀ i, BlockToRefinementMap π δ v i) (i : Fin B.length) :
    Submodule ℂ (GeneralLinear (B.size i) F → ℂ) :=
  LinearMap.range ((inducedKFinite (δ i) (fun j => (v i j : ℂ))).subtype.comp (T i).val)

private theorem refinedBlock_inverse (T : ∀ i, BlockToRefinementMap π δ v i)
    (hT : ∀ i, Function.Injective (T i).val) :
    ∃ L : ∀ i, (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ),
      (∀ i w, w ∈ refinedBlockFunctionRange T i → L i w ∈ (π i).KFinite) ∧
      (∀ i w, w ∈ refinedBlockFunctionRange T i → extendBlockToRefinement T i (L i w) = w) ∧
      ∀ i w, w ∈ refinedBlockFunctionRange T i → ∀ k ∈ unitaryCompact F (B.size i),
        L i (fun x => w (x * k)) = fun x => L i w (x * k) := by
  choose L hL using fun i => (T i).val.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hT i))
  let U (i : Fin B.length) := extendLinear (inducedKFinite (δ i) (fun j => (v i j : ℂ)))
    ((π i).KFinite.subtype.comp (L i))
  have he (i) (p : (π i).KFinite) : U i ((T i).val p).val = p.val := by
    change extendLinear (inducedKFinite (δ i) (fun j => (v i j : ℂ)))
      ((π i).KFinite.subtype.comp (L i)) ((T i).val p).val = p.val
    rw [extendLinear_apply]
    exact congrArg Subtype.val (LinearMap.congr_fun (hL i) p)
  refine ⟨U, ?_, ?_, ?_⟩
  · rintro i w ⟨p, rfl⟩
    change U i ((T i).val p).val ∈ (π i).KFinite
    rw [he]
    exact p.property
  · rintro i w ⟨p, rfl⟩
    change extendBlockToRefinement T i (U i ((T i).val p).val) = ((T i).val p).val
    rw [he, extendBlockToRefinement_apply]
  · rintro i w ⟨p, rfl⟩ k hk
    let q := unitaryCompactMatrix F (B.size i) ⟨k, hk⟩
    have hq : Unitary.toUnits q = k := toUnits_unitaryCompactMatrix F (B.size i) ⟨k, hk⟩
    have h := (HarishChandraPair.mem_coefficientIntertwiners.mp (T i).property).1 q p
    change U i (fun x => ((T i).val p).val (x * k)) = fun x => U i ((T i).val p).val (x * k)
    have hr : ((T i).val ((π i).gkRep q p)).val = fun x => ((T i).val p).val (x * k) := by
      rw [h]
      change Whittaker.rightTranslation ℂ (GeneralLinear (B.size i) F) (Unitary.toUnits q)
        ((T i).val p).val = _
      rw [hq]
      rfl
    rw [← hr, he, he]
    change Whittaker.rightTranslation ℂ (GeneralLinear (B.size i) F) (Unitary.toUnits q) p.val = _
    rw [hq]
    rfl

private theorem eq_of_coarse_compact_slices (s : Fin B.length → ℂ)
    {f g : inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s)}
    (h : ∀ k : unitaryCompact F N, slice B s f.val k.val = slice B s g.val k.val) : f = g := by
  apply compactRestriction_injective (refinedParameter B S v s)
  funext k m
  let p := (flattenedLeviEquiv F B S m).val
  have hp := congrFun (h k) p
  change (inducingCharacter B s p)⁻¹ * f.val (B.leviEmbedding F p * k.val) =
    (inducingCharacter B s p)⁻¹ * g.val (B.leviEmbedding F p * k.val) at hp
  have he := mul_left_cancel₀ (inv_ne_zero (inducingCharacter_ne_zero s p)) hp
  change (inducingCharacter (B.flatten S) (refinedParameter B S v s) m)⁻¹ *
      f.val ((B.flatten S).leviEmbedding F m * k.val) =
    (inducingCharacter (B.flatten S) (refinedParameter B S v s) m)⁻¹ *
      g.val ((B.flatten S).leviEmbedding F m * k.val)
  rw [← flattenedLeviEquiv_embedding F B S m, he]

private theorem exists_inverse_chart (hExt : CompactSliceExtensionFor F)
    (T : ∀ i, BlockToRefinementMap π δ v i) (hT : ∀ i, Function.Injective (T i).val)
    (s : Fin B.length → ℂ) (f : inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s))
    (hf : ∀ k : unitaryCompact F N, slice B s f.val k.val ∈ leviSpan (refinedBlockFunctionRange T)) :
    ∃ g : inducedKFinite π s, ∀ k : unitaryCompact F N,
      tensorOp (extendBlockToRefinement T) (slice B s g.val k.val) = slice B s f.val k.val := by
  obtain ⟨L, hL, hInv, htr⟩ := refinedBlock_inverse T hT
  let t := refinedParameter B S v s
  let ρ := inducedRep (flattenedBlocks δ) t
  let C : inducedKFinite (flattenedBlocks δ) t →ₗ[ℂ] CompactChart F B :=
    LinearMap.pi fun k => (tensorOp L).comp ((sliceLinear s k.val).comp
      (inducedKFinite (flattenedBlocks δ) t).subtype)
  let φ := C f
  have hC (a k : unitaryCompact F N) : C (ρ (unitaryCompactMatrix F N k) f) a = φ (a * k) := by
    change tensorOp L (slice B s (Whittaker.rightTranslation ℂ (GeneralLinear N F)
      (Unitary.toUnits (unitaryCompactMatrix F N k)) f.val) a.val) =
      tensorOp L (slice B s f.val (a.val * k.val))
    rw [toUnits_unitaryCompactMatrix, slice_mul_right]
  have hcov : CompactCovariantSlices π φ := by
    refine ⟨fun k => ?_, fun q k m => ?_⟩
    · rw [leviProduct_eq_leviSpan]
      exact tensorOp_mem (fun i w hw => (hL i w hw).1) (hf k)
    · change tensorOp L (slice B s f.val (B.leviEmbedding F q.val * k.val)) m =
        tensorOp L (slice B s f.val k.val) (m * q.val)
      have hs : slice B s f.val (B.leviEmbedding F q.val * k.val) =
          fun p => slice B s f.val k.val (p * q.val) :=
        funext fun p => (PrincipalSeries.slice_mul_unitary s f.val k.val p q.val
          (mem_unitaryCompact_of_mem_leviCompact q.property)).symm
      rw [hs, tensorOp_translate q.val (fun i w hw =>
        htr i w hw (q.val i) (mem_unitaryCompact_of_mem_leviCompact q.property i)) (hf k)]
  have hc (m : B.Levi F) : Continuous fun k => φ k m := by
    let ℓ := (LinearMap.proj m).comp ((LinearMap.proj (1 : unitaryCompact F N)).comp C)
    have h := kFiniteRep_continuous (inducedSpace (flattenedBlocks δ) t) (fun _ hg => hg.1)
      (fun q _ _ hg => rightTranslation_mem_inducedSpace hg q) f ℓ
    refine (h.comp (continuous_unitaryCompactMatrix F N)).congr fun k => ?_
    change C (ρ (unitaryCompactMatrix F N k) f) 1 m = φ k m
    rw [hC, one_mul]
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      fun a : unitaryCompact F N => φ (a * k))) := by
    let W := FiniteVectors.orbitSpan ρ f
    have : FiniteDimensional ℂ W := kFiniteRep_isFiniteVector (inducedSpace (flattenedBlocks δ) t)
      (fun q _ _ hg => rightTranslation_mem_inducedSpace hg q) f
    apply Submodule.finiteDimensional_of_le (S₂ := W.map C)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨ρ (unitaryCompactMatrix F N k) f, FiniteVectors.action_mem_orbitSpan ρ _ f,
      funext fun a => hC a k⟩
  obtain ⟨g, hg⟩ := hExt N B π s φ hcov hc hfin
  refine ⟨g, fun k => ?_⟩
  change tensorOp (extendBlockToRefinement T) (compactRestriction g k) = _
  rw [hg]
  exact tensorOp_tensorOp_of_leftInverse hInv (hf k)

/-- The induced embedding has as its range precisely the functions with
coarse compact slices in the product span of the block ranges. -/
def RefinedInducedEmbeddingRangeFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (S : BlockRefinement B) (_κ : CompactFactor F N)
    (π : Blocks F B) (δ : ∀ i, Blocks F (S i)) (v : ∀ i, Fin (S i).length → ℝ)
    (T : ∀ i, BlockToRefinementMap π δ v i), (∀ i, Function.Injective (T i).val) →
    ∃ (E : ∀ s, InducedMap π s (flattenedBlocks δ) (refinedParameter B S v s))
      (e : CompactChart F B →ₗ[ℂ] CompactChart F (B.flatten S)),
      (∀ s, Function.Injective (E s).val) ∧
      (∀ s f, compactRestriction ((E s).val f) = e (compactRestriction f)) ∧
      ∀ s (f : inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s)),
        f ∈ LinearMap.range (E s).val ↔
          ∀ k : unitaryCompact F N, slice B s f.val k.val ∈ leviSpan (refinedBlockFunctionRange T)

theorem refinedInducedEmbeddingRangeFor_of_extension (hExt : CompactSliceExtensionFor F) :
    RefinedInducedEmbeddingRangeFor F := by
  intro N B S κ π δ v T hT
  obtain ⟨E, e, hE, he, hslice⟩ := refinedInducedEmbedding F N B S κ π δ v T hT
  refine ⟨E, e, hE, he, fun s f => ⟨?_, ?_⟩⟩
  · rintro ⟨g, rfl⟩ k
    rw [hslice]
    refine tensorOp_mem (fun i w hw => ?_) ((kFiniteLeviProduct_eq_leviSpan π).le
      (slice_mem_kFiniteLeviProduct g k))
    exact ⟨⟨w, hw⟩, (extendBlockToRefinement_apply T i ⟨w, hw⟩).symm⟩
  · intro hf
    obtain ⟨g, hg⟩ := exists_inverse_chart hExt T hT s f hf
    exact ⟨g, eq_of_coarse_compact_slices s fun k => (hslice s g k).trans (hg k)⟩

/-- The compact slice characterization of the image over the real and complex fields. -/
def RefinedInducedEmbeddingRangeStatement : Prop :=
  RefinedInducedEmbeddingRangeFor ℝ ∧ RefinedInducedEmbeddingRangeFor ℂ

theorem refinedInducedEmbeddingRange : RefinedInducedEmbeddingRangeStatement :=
  ⟨refinedInducedEmbeddingRangeFor_of_extension compactSliceExtension.1,
    refinedInducedEmbeddingRangeFor_of_extension compactSliceExtension.2⟩

end Langlands.NormalizedIntertwining.Archimedean
