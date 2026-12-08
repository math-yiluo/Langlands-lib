import Langlands.Representation.Archimedean.SmoothKFiniteAdmissibility
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactLevi
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointFlattenSlices
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite

/-!
# Induction of embeddings into refined blocks

Maps of block coefficient modules to inner inductions give a map from the
outer induction to the flattened induction. The map acts on compact charts
independently of the outer exponents and preserves injectivity of block maps.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {S : BlockRefinement B}

private abbrev innerFinite (δ : ∀ i, Blocks F (S i)) (v : ∀ i, Fin (S i).length → ℝ)
    (i : Fin B.length) : Submodule ℂ (GeneralLinear (B.size i) F → ℂ) :=
  inducedKFinite (δ i) (fun j => (v i j : ℂ))

/-- A block map into the normalized induction of its refinement. -/
abbrev BlockToRefinementMap (π : Blocks F B) (δ : ∀ i, Blocks F (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (i : Fin B.length) :=
  ↥(HarishChandraPair.coefficientIntertwiners (π i).gkRep (π i).gkLie
    (inducedRep (δ i) fun j => (v i j : ℂ)) (inducedLie (δ i) fun j => (v i j : ℂ)))

/-- Extend the underlying block map to the space of all scalar functions. -/
def extendBlockToRefinement {π : Blocks F B} {δ : ∀ i, Blocks F (S i)}
    {v : ∀ i, Fin (S i).length → ℝ} (T : ∀ i, BlockToRefinementMap π δ v i) (i : Fin B.length) :
    (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ) :=
  extendLinear (π i).KFinite ((innerFinite δ v i).subtype ∘ₗ (T i).val)

theorem extendBlockToRefinement_apply {π : Blocks F B} {δ : ∀ i, Blocks F (S i)}
    {v : ∀ i, Fin (S i).length → ℝ} (T : ∀ i, BlockToRefinementMap π δ v i) (i : Fin B.length)
    (f : (π i).KFinite) : extendBlockToRefinement T i f.val = ((T i).val f).val :=
  extendLinear_apply _ _ f

private theorem block_translate {d : ℕ} {π : Block F d} (k : unitaryCompact F d)
    (f : π.KFinite) : (π.gkRep (unitaryCompactMatrix F d k) f).val = (fun x => f.val (x * k.val)) := by
  change Whittaker.rightTranslation ℂ (GeneralLinear d F)
    (Unitary.toUnits (unitaryCompactMatrix F d k)) f.val = _
  rw [toUnits_unitaryCompactMatrix]
  rfl

private theorem block_derivative {d : ℕ} {π : Block F d} (Y : Matrix (Fin d) (Fin d) F)
    (f : π.KFinite) : (π.gkLie (1 ⊗ₜ Y) f).val = rightDerivative (matrixModel F d) Y f.val :=
  kFiniteLie_one_tmul_apply_coe _ _ _ _ Y f

private theorem induced_translate {n : ℕ} {C : BlockShape n} {δ : Blocks F C}
    {v : Fin C.length → ℂ} (k : unitaryCompact F n) (f : inducedKFinite δ v) :
    (inducedRep δ v (unitaryCompactMatrix F n k) f).val = (fun x => f.val (x * k.val)) := by
  change Whittaker.rightTranslation ℂ (GeneralLinear n F)
    (Unitary.toUnits (unitaryCompactMatrix F n k)) f.val = _
  rw [toUnits_unitaryCompactMatrix]
  rfl

private theorem induced_derivative {n : ℕ} {C : BlockShape n} {δ : Blocks F C}
    {v : Fin C.length → ℂ} (X : Matrix (Fin n) (Fin n) F) (f : inducedKFinite δ v) :
    (inducedLie δ v (1 ⊗ₜ X) f).val = rightDerivative (matrixModel F n) X f.val :=
  kFiniteLie_one_tmul_apply_coe _ _ _ _ X f

private def embeddingTransferData {π : Blocks F B} {δ : ∀ i, Blocks F (S i)}
    {v : ∀ i, Fin (S i).length → ℝ} (T : ∀ i, BlockToRefinementMap π δ v i)
    (s : Fin B.length → ℂ) : TransferData F B s (innerFinite δ v) where
  S := inducedKFinite π s
  U := fun i => (π i).KFinite
  L := extendBlockToRefinement T
  smooth _ hf := hf.1.1
  translate f hf k hk := by
    change (fun x => f (x * k)) ∈ inducedKFinite π s
    rw [← induced_translate ⟨k, hk⟩ ⟨f, hf⟩]
    exact (inducedRep π s (unitaryCompactMatrix F N ⟨k, hk⟩) ⟨f, hf⟩).property
  derivative f hf X := by
    rw [← induced_derivative X ⟨f, hf⟩]
    exact (inducedLie π s (1 ⊗ₜ X) ⟨f, hf⟩).property
  invariant _ hf := (hf.1.2 []).1
  finite _ hf := (mem_kFiniteVectors_iff _ _ _).mp hf.2
  slice_mem f hf := (kFiniteLeviProduct_eq_leviSpan π).le (slice_mem_kFiniteLeviProduct ⟨f, hf⟩ 1)
  smooth_U i f hf := (π i).smooth f hf.1
  smooth_V _ _ hf := hf.1.1
  mem_L i f hf := by
    rw [extendBlockToRefinement_apply T i ⟨f, hf⟩]
    exact ((T i).val ⟨f, hf⟩).property
  translate_L i f hf k hk := by
    let b : (π i).KFinite := ⟨f, hf⟩
    let q := unitaryCompactMatrix F (B.size i) ⟨k, hk⟩
    have he := (HarishChandraPair.mem_coefficientIntertwiners.mp (T i).property).1 q b
    rw [← block_translate ⟨k, hk⟩ b, extendBlockToRefinement_apply,
      extendBlockToRefinement_apply T i b, he, induced_translate]
  derivative_L i f hf Y := by
    let b : (π i).KFinite := ⟨f, hf⟩
    have he := (HarishChandraPair.mem_coefficientIntertwiners.mp (T i).property).2 (1 ⊗ₜ Y) b
    rw [← block_derivative Y b, extendBlockToRefinement_apply,
      extendBlockToRefinement_apply T i b, he, induced_derivative]

private theorem transfer_finite {V : ∀ i, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}
    {s : Fin B.length → ℂ} (D : TransferData F B s V) (κ : CompactFactor F N)
    {f : GeneralLinear N F → ℂ} (hf : f ∈ D.S) :
    D.transfer κ f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (GeneralLinear N F))
      (unitaryCompact F N) := by
  let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (GeneralLinear N F) k.val f)
  have : FiniteDimensional ℂ W := D.finite f hf
  apply (mem_kFiniteVectors_iff _ _ _).mpr
  refine Submodule.finiteDimensional_of_le (S₂ := W.map (D.transfer κ)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, D.transfer_rightTranslation κ hf k.property⟩

private def inducedEmbedding {π : Blocks F B} {δ : ∀ i, Blocks F (S i)}
    {v : ∀ i, Fin (S i).length → ℝ} (κ : CompactFactor F N)
    (T : ∀ i, BlockToRefinementMap π δ v i) (s : Fin B.length → ℂ) :
    InducedMap π s (flattenedBlocks δ) (refinedParameter B S v s) := by
  let D := embeddingTransferData T s
  have hD (f : GeneralLinear N F → ℂ) (hf : f ∈ D.S) :
      D.transfer κ f ∈ inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s) := by
    apply flattenGroupedInduction F N κ B S δ s v _ (D.transfer_smooth κ hf)
      (transfer_finite D κ hf) (fun _ hu g => D.transfer_unipotent κ hf hu g)
    apply D.transfer_slice_mem_of κ (fun i _ hf => hf.1.2 []) _ hf
    intro i p g hg
    refine ⟨fun u hu x => ?_, fun x => ?_⟩
    · change g (u * x * p) = g (x * p)
      rw [mul_assoc, hg.1 u hu]
    · change slice (S i) _ (Whittaker.rightTranslation ℂ (GeneralLinear (B.size i) F) p g) x ∈ _
      rw [← slice_mul_right]
      exact hg.2 _
  let A := (D.transfer κ).restrict hD
  refine ⟨A, mem_coefficientIntertwiners_of_real A (fun q f => ?_) (fun X f => ?_)⟩
  · apply Subtype.ext
    change D.transfer κ (Whittaker.rightTranslation ℂ (GeneralLinear N F) (Unitary.toUnits q) f.val) =
      Whittaker.rightTranslation ℂ (GeneralLinear N F) (Unitary.toUnits q) (D.transfer κ f.val)
    exact D.transfer_rightTranslation κ f.property q.property
  · apply Subtype.ext
    change D.transfer κ (inducedLie π s (1 ⊗ₜ X) f).val =
      (inducedLie (flattenedBlocks δ) (refinedParameter B S v s) (1 ⊗ₜ X) (A f)).val
    rw [induced_derivative, induced_derivative]
    exact (D.transfer_rightDerivative κ f.property X).symm

private def flattenLeviSlice (v : ∀ i, Fin (S i).length → ℝ) :
    (B.Levi F → ℂ) →ₗ[ℂ] ((B.flatten S).Levi F → ℂ) where
  toFun φ m :=
    let a := flattenedLeviProductEquiv F B S m
    (∏ i, inducingCharacter (S i) (fun j => (v i j : ℂ)) (a i))⁻¹ *
      φ (fun i => (S i).leviEmbedding F (a i))
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' c φ := by
    funext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem slice_flattenLeviSlice (v : ∀ i, Fin (S i).length → ℝ)
    (s : Fin B.length → ℂ) (f : GeneralLinear N F → ℂ) (g : GeneralLinear N F) :
    slice (B.flatten S) (refinedParameter B S v s) f g = flattenLeviSlice v (slice B s f g) := by
  funext m
  let a := flattenedLeviProductEquiv F B S m
  have hc := refinedInducingCharacter F N B S s v a
  rw [MulEquiv.symm_apply_apply] at hc
  change (inducingCharacter (B.flatten S) (refinedParameter B S v s) m)⁻¹ *
      f ((B.flatten S).leviEmbedding F m * g) =
    (∏ i, inducingCharacter (S i) (fun j => (v i j : ℂ)) (a i))⁻¹ *
      ((inducingCharacter B s (fun i => (S i).leviEmbedding F (a i)))⁻¹ *
        f (B.leviEmbedding F (fun i => (S i).leviEmbedding F (a i)) * g))
  rw [← flattenedLeviEquiv_embedding F B S m, hc]
  simp only [mul_inv]
  ac_rfl

/-- Block embeddings into the inner inductions lift to injective maps into
the flattened inductions with a fixed map on the compact charts. -/
def RefinedInducedEmbeddingStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (B : BlockShape N) (S : BlockRefinement B)
    (_κ : CompactFactor F N) (π : Blocks F B) (δ : ∀ i, Blocks F (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (T : ∀ i, BlockToRefinementMap π δ v i),
    (∀ i, Function.Injective (T i).val) →
    ∃ (E : ∀ s, InducedMap π s (flattenedBlocks δ) (refinedParameter B S v s))
      (e : CompactChart F B →ₗ[ℂ] CompactChart F (B.flatten S)),
      (∀ s, Function.Injective (E s).val) ∧
      (∀ s f, compactRestriction ((E s).val f) = e (compactRestriction f)) ∧
      ∀ s f (k : unitaryCompact F N),
        slice B s ((E s).val f).val k.val =
          tensorOp (extendBlockToRefinement T) (slice B s f.val k.val)

theorem refinedInducedEmbedding : RefinedInducedEmbeddingStatement := by
  intro F _ N B S κ π δ v T hT
  let e : CompactChart F B →ₗ[ℂ] CompactChart F (B.flatten S) := LinearMap.pi fun k =>
    (flattenLeviSlice v).comp ((tensorOp (extendBlockToRefinement T)).comp (LinearMap.proj k))
  refine ⟨inducedEmbedding κ T, e, ?_, ?_, ?_⟩
  · intro s f g hfg
    choose L hL using fun i => (T i).val.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hT i))
    let U (i : Fin B.length) := extendLinear (innerFinite δ v i) ((π i).KFinite.subtype ∘ₗ L i)
    have hU (i : Fin B.length) (w : GeneralLinear (B.size i) F → ℂ) (hw : w ∈ (π i).KFinite) :
        U i (extendBlockToRefinement T i w) = w := by
      rw [extendBlockToRefinement_apply T i ⟨w, hw⟩]
      change extendLinear (innerFinite δ v i) ((π i).KFinite.subtype ∘ₗ L i)
        ((T i).val ⟨w, hw⟩).val = w
      rw [extendLinear_apply]
      exact congrArg Subtype.val (LinearMap.congr_fun (hL i) ⟨w, hw⟩)
    apply compactRestriction_injective s
    funext k
    change slice B s f.val k.val = slice B s g.val k.val
    let D := embeddingTransferData T s
    have he (f : inducedKFinite π s) :
        tensorOp U (slice B s (D.transfer κ f.val) k.val) = slice B s f.val k.val := by
      rw [D.slice_transfer_of_mem κ f.property k.property]
      exact tensorOp_tensorOp_of_leftInverse hU (D.slice_mem_of_mem_compact f.property k.property)
    rw [← he f, ← he g]
    exact congrArg (fun z => tensorOp U (slice B s z k.val)) (congrArg Subtype.val hfg)
  · intro s f
    funext k
    let D := embeddingTransferData T s
    change slice (B.flatten S) (refinedParameter B S v s) (D.transfer κ f.val) k.val =
      flattenLeviSlice v (tensorOp (extendBlockToRefinement T) (slice B s f.val k.val))
    rw [slice_flattenLeviSlice, D.slice_transfer_of_mem κ f.property k.property]
    rfl
  · intro s f k
    exact (embeddingTransferData T s).slice_transfer_of_mem κ f.property k.property

end Langlands.NormalizedIntertwining.Archimedean
