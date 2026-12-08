import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointFlattenSlices
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof

/-!
# Change of inner exponents on grouped slices

An exponent change on the flattened induction applies the tensor of the inner
exponent changes to a grouped compact slice in the span of inner products.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor
open Langlands.Global.ArchimedeanCompactBlocks

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {S : BlockRefinement B}

/-- The parameter of a contiguous refinement with complex inner exponents. -/
abbrev complexRefinedParameter (B : BlockShape N) (S : BlockRefinement B)
    (v : ∀ i, Fin (S i).length → ℂ) (s : Fin B.length → ℂ) : Fin (B.flatten S).length → ℂ :=
  fun j => let q := (B.flattenBlockEquiv S).symm j; s q.1 + v q.1 q.2

private theorem detCharacter_add {d : ℕ} (a b : ℂ) (g : GeneralLinear d F) :
    detCharacter F d (a + b) g = detCharacter F d a g * detCharacter F d b g := by
  unfold detCharacter
  exact Complex.cpow_add _ _ (by exact_mod_cast (Units.ne_zero (normalizedDeterminantAbs F d g)))

private theorem detCharacter_levi (B : BlockShape N) (a : ℂ) (m : B.Levi F) :
    detCharacter F N a (B.leviEmbedding F m) = ∏ i, detCharacter F (B.size i) a (m i) := by
  have hAbs : normalizedDeterminantAbs F N (B.leviEmbedding F m) =
      ∏ i, normalizedDeterminantAbs F (B.size i) (m i) := by
    unfold normalizedDeterminantAbs
    rw [MonoidHom.comp_apply, Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod]
    rfl
  simp only [detCharacter, hAbs, Units.coe_prod, NNReal.coe_prod]
  exact InductionStages.cpow_prod_ofReal _ _ (fun _ => NNReal.coe_nonneg _) _

/-- The inducing character factors over the coarse and inner Levis for complex exponents. -/
theorem complexRefinedInducingCharacter (s : Fin B.length → ℂ)
    (v : ∀ i, Fin (S i).length → ℂ) (m : ∀ i, (S i).Levi F) :
    inducingCharacter (B.flatten S) (complexRefinedParameter B S v s)
        ((flattenedLeviProductEquiv F B S).symm m) =
      inducingCharacter B s (fun i => (S i).leviEmbedding F (m i)) *
        ∏ i, inducingCharacter (S i) (v i) (m i) := by
  simp only [inducingCharacter_eq_prodFun, prodFun]
  rw [← Equiv.prod_comp (B.flattenBlockEquiv S), Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [detCharacter_levi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  let e := B.flattenBlockEquiv S
  have hhalf := blockHalfExponent_flatten B S i j
  have hsum : (s i + v i j) +
      (blockHalfExponent (B.flatten S).size (e ⟨i, j⟩) : ℂ) =
      (s i + (blockHalfExponent B.size i : ℂ)) +
        (v i j + (blockHalfExponent (S i).size j : ℂ)) := by
    rw [hhalf, Complex.ofReal_add]
    ring
  simp only [complexRefinedParameter, flattenedLeviProductEquiv_symm_apply, Equiv.symm_apply_apply]
  let q := e.symm (e ⟨i, j⟩)
  change detCharacter F ((S q.1).size q.2)
    (s i + v q.1 q.2 + (blockHalfExponent (B.flatten S).size (e ⟨i, j⟩) : ℂ))
    (m q.1 q.2) = _
  have hq : q = ⟨i, j⟩ := e.symm_apply_apply _
  generalize q = q' at hq ⊢
  subst q'
  rw [hsum, detCharacter_add]

private theorem innerUnipotent_mem_flattened (u : B.Levi F)
    (hu : ∀ i, u i ∈ (S i).unipotentSubgroup F) :
    B.leviEmbedding F u ∈ (B.flatten S).unipotentSubgroup F := by
  rw [← Parabolic.flattenedUnipotentComparison F N B S]
  let p := B.leviInParabolic F u
  refine (Parabolic.mem_leviPreimage_iff F B _ (B.leviEmbedding F u)).mpr ⟨p.property, ?_⟩
  change B.leviProjection F p ∈ refinedUnipotent F B S
  rw [show B.leviProjection F p = u from B.leviProjection_section F u]
  exact (mem_refinedUnipotent F B S u).mpr hu

/-- The inner compact-picture exponent change extended to scalar functions. -/
def extendInnerParameterChange (δ : ∀ i, Blocks F (S i))
    (v v' : ∀ i, Fin (S i).length → ℂ) (i : Fin B.length) :
    (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ) :=
  extendLinear (inducedKFinite (δ i) (v i)) ((inducedKFinite (δ i) (v' i)).subtype.comp
    (changeExponents (S i) (δ i) (v i) (v' i)))

/-- Changing the fine exponents with one fixed outer parameter changes each
inner factor of a grouped compact slice in its own compact picture. -/
def RefinedParameterTransportStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (B : BlockShape N) (S : BlockRefinement B)
    (δ : ∀ i, Blocks F (S i)) (s : Fin B.length → ℂ) (v v' : ∀ i, Fin (S i).length → ℂ)
    (f : inducedKFinite (flattenedBlocks δ) (complexRefinedParameter B S v s))
    (k : unitaryCompact F N),
    slice B s f.val k.val ∈ leviSpan (fun i => inducedKFinite (δ i) (v i)) →
    slice B s (changeExponents (B.flatten S) (flattenedBlocks δ) (complexRefinedParameter B S v s)
      (complexRefinedParameter B S v' s) f).val k.val =
        tensorOp (extendInnerParameterChange δ v v') (slice B s f.val k.val)

set_option maxHeartbeats 2400000 in
theorem refinedParameterTransport : RefinedParameterTransportStatement := by
  intro F _ N B S δ s v v' f k hf
  let t := complexRefinedParameter B S v s
  let t' := complexRefinedParameter B S v' s
  let f' := changeExponents (B.flatten S) (flattenedBlocks δ) t t' f
  funext m
  choose p q hp using fun i => exists_parabolic_mul_unitary (B := S i) (m i)
  choose u hu hpu using fun i => eq_unipotent_mul_leviEmbedding (p i)
  let a (i : Fin B.length) := (S i).leviProjection F (p i)
  let b := (flattenedLeviProductEquiv F B S).symm a
  let k' := compactLeviEmbedding F B q * k
  have hb : (B.flatten S).leviEmbedding F b = B.leviEmbedding F (fun i => (S i).leviEmbedding F (a i)) := by
    have h := flattenedLeviEquiv_embedding F B S b
    rw [show (flattenedLeviEquiv F B S b).val = (fun i => (S i).leviEmbedding F (a i)) by
      change (fun i => (S i).leviEmbedding F ((flattenedLeviProductEquiv F B S b) i)) = _
      rw [show flattenedLeviProductEquiv F B S b = a from MulEquiv.apply_symm_apply _ _]] at h
    exact h.symm
  have htuple : m = (u * (fun i => (S i).leviEmbedding F (a i))) * (fun i => (q i).val) := by
    funext i
    change m i = (u i * (S i).leviEmbedding F (a i)) * (q i).val
    exact (hp i).trans (congrArg (fun g => g * (q i).val) (hpu i))
  have hsplit : B.leviEmbedding F m * k.val = B.leviEmbedding F u *
      ((B.flatten S).leviEmbedding F b * k'.val) := by
    dsimp only [k']
    rw [htuple, map_mul, map_mul, hb, Subgroup.coe_mul, compactLeviEmbedding_val]
    simp only [mul_assoc]
  have heval (r : Fin (B.flatten S).length → ℂ) (g : inducedKFinite (flattenedBlocks δ) r) :
      g.val (B.leviEmbedding F m * k.val) =
        inducingCharacter (B.flatten S) r b * compactRestriction g k' b := by
    have hU (x : GeneralLinear N F) : g.val (B.leviEmbedding F u * x) = g.val x :=
      (g.property.1.2 []).1 _ (innerUnipotent_mem_flattened u hu) x
    rw [hsplit, hU]
    change g.val ((B.flatten S).leviEmbedding F b * k'.val) =
      inducingCharacter (B.flatten S) r b * ((inducingCharacter (B.flatten S) r b)⁻¹ *
        g.val ((B.flatten S).leviEmbedding F b * k'.val))
    rw [← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero r b), one_mul]
  let c (i : Fin B.length) := inducingCharacter (S i) (v' i) (a i) *
    (inducingCharacter (S i) (v i) (a i))⁻¹
  have hchar : (∏ i, c i) * inducingCharacter (B.flatten S) t b =
      inducingCharacter (B.flatten S) t' b := by
    change (∏ i, c i) * inducingCharacter (B.flatten S) (complexRefinedParameter B S v s)
      ((flattenedLeviProductEquiv F B S).symm a) =
      inducingCharacter (B.flatten S) (complexRefinedParameter B S v' s)
        ((flattenedLeviProductEquiv F B S).symm a)
    rw [complexRefinedInducingCharacter, complexRefinedInducingCharacter, mul_left_comm,
      ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by
      change (inducingCharacter (S i) (v' i) (a i) * (inducingCharacter (S i) (v i) (a i))⁻¹) *
        inducingCharacter (S i) (v i) (a i) = inducingCharacter (S i) (v' i) (a i)
      rw [mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero (v i) (a i)), mul_one]
  have hscale : f'.val (B.leviEmbedding F m * k.val) = (∏ i, c i) * f.val (B.leviEmbedding F m * k.val) := by
    rw [heval t' f', heval t f, ← mul_assoc, hchar]
    change inducingCharacter (B.flatten S) t' b * compactRestriction
      (changeExponents (B.flatten S) (flattenedBlocks δ) t t' f) k' b = _
    rw [compactRestriction_changeExponents]
  let L := extendInnerParameterChange δ v v'
  have hL (i : Fin B.length) (g : GeneralLinear (B.size i) F → ℂ)
      (hg : g ∈ inducedKFinite (δ i) (v i)) : L i g (m i) = c i * g (m i) := by
    let g₀ : inducedKFinite (δ i) (v i) := ⟨g, hg⟩
    let g₁ := changeExponents (S i) (δ i) (v i) (v' i) g₀
    have h1 : L i g = g₁.val := extendLinear_apply_of_mem _ _ hg
    rw [h1, hp i]
    change g₁.val ((p i).val * (q i).val) = c i * g₀.val ((p i).val * (q i).val)
    rw [apply_parabolic_mul_unitary g₁, apply_parabolic_mul_unitary g₀]
    change inducingCharacter (S i) (v' i) (a i) * compactRestriction
        (changeExponents (S i) (δ i) (v i) (v' i) g₀) (q i) (a i) =
      c i * (inducingCharacter (S i) (v i) (a i) * compactRestriction g₀ (q i) (a i))
    rw [compactRestriction_changeExponents, ← mul_assoc]
    simp only [c, mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero (v i) (a i)), mul_one]
  have hTensor (φ : B.Levi F → ℂ) (hφ : φ ∈ leviSpan (fun i => inducedKFinite (δ i) (v i))) :
      tensorOp L φ m = (∏ i, c i) * φ m := by
    refine leviSpan_induction (p := fun φ => tensorOp L φ m = (∏ i, c i) * φ m)
      (fun z hz => ?_) ?_ ?_ ?_ hφ
    · rw [tensorOp_prodFun]
      simp only [prodFun, hL _ _ (hz _), Finset.prod_mul_distrib]
    · simp only [map_zero, Pi.zero_apply, mul_zero]
    · intro a b ha hb
      rw [map_add, Pi.add_apply, ha, hb]
      exact (mul_add _ _ _).symm
    · intro a p hp
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, hp]
      ring
  change slice B s f'.val k.val m = tensorOp L (slice B s f.val k.val) m
  rw [hTensor _ hf, slice, slice, hscale]
  ring

end Langlands.NormalizedIntertwining.Archimedean
