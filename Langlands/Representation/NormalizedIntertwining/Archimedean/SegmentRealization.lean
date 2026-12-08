import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedValueUniqueness
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs

/-!
# The archimedean segment realization for blocks with unique Langlands parameters

Consider blocks whose Langlands parameters are unique up to order. The reversal inside segments,
restricted along `t ↦ (ψ_i(a) + t_i)`, is holomorphic everywhere, and its image is realized by
the induced embeddings `E(t)`. This gives `SegmentRealizationFor` (base vectors
`ψ_i(j) = k_i/2 - j`), its variants for blocks with a property, and a variant with offsets.
See the paired Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)

/-- Normalizing factors of the segment blocks do not depend on the choice of Langlands
parameters, when the parameters of the `π_i` are unique up to order and the pair factors do
not depend on the order of the blocks. -/
theorem segment_normalizingFactors_eq (c : Fˣ)
    (hL : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hE : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys c z = S.pairEpsilon xs' ys' c z)
    {m : ℕ} {n k : Fin m → ℕ} {π : ∀ i, Block F (n i + 1)}
    (hperm : ∀ i (ds es : List S.Param), S.IsParameter (π i) ds → S.IsParameter (π i) es →
      ds.Perm es) :
    ∀ ds ds', IsBlockParameters S (segmentBlocks k π) ds →
      IsBlockParameters S (segmentBlocks k π) ds' →
      normalizingNumerator S (segmentReversal k) ds =
          normalizingNumerator S (segmentReversal k) ds' ∧
        normalizingDenominator S (segmentReversal k) ds c =
          normalizingDenominator S (segmentReversal k) ds' c :=
  fun _ _ hds hds' => normalizingFactors_eq_of_perm S (segmentReversal k) c hL hE
    fun j => hperm _ _ _ (hds j) (hds' j)

/-- **The segment realization on the segment shape**, for base vectors `ψ_i` of the segments:
if the image `J_i` is the image of a regular value at `ψ_i` of the normalized reversal of segment
`i`, the reversal inside segments restricted along `t ↦ (ψ_i(a) + t_i)` is holomorphic and its
image is realized by the induced embeddings. -/
theorem segmentRealization_segParam (c : Fˣ)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hL : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hE : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys c z = S.pairEpsilon xs' ys' c z)
    {m : ℕ} (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (hperm : ∀ i (ds es : List S.Param), S.IsParameter (π i) ds → S.IsParameter (π i) es →
      ds.Perm es)
    (ψ : ∀ i, Fin (k i + 1) → ℂ) (J : Blocks F (segmentBlockShape n k))
    (hJ : ∀ i, ∃ A, IsNormalizedValue S c
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (ψ i) A ∧
      IsIsomorphicToRange (J i).gkRep (J i).gkLie
        (inducedRep
          (permutedBlocks (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun _ => π i)
          (permutedParameter (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm (ψ i)))
        (inducedLie
          (permutedBlocks (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun _ => π i)
          (permutedParameter (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm (ψ i)))
        A.1) :
    (∀ t, IsHolomorphicAt (IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := segmentShape n k) (segmentReversal k)
        (segmentBlocks k π)) (segParam ψ)) t) ∧
    ∃ E : ∀ t : Fin m → ℂ, InducedMap (B := segmentBlockShape n k) J t
        (B' := permutedShape (segmentShape n k) (segmentReversal k))
        (permutedBlocks (B := segmentShape n k) (segmentReversal k) (segmentBlocks k π))
        (permutedParameter (B := segmentShape n k) (segmentReversal k) (segParam ψ t)),
      (∃ e : CompactChart F (segmentBlockShape n k) →ₗ[ℂ]
          CompactChart F (permutedShape (segmentShape n k) (segmentReversal k)),
        ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) ∧
      (∀ t, Function.Injective (E t).1) ∧
      (∀ t A₂, IsValueAt (IsRestrictedPresentation
        (IsNormalizedPresentation S c (B := segmentShape n k) (segmentReversal k)
          (segmentBlocks k π)) (segParam ψ)) t A₂ →
        LinearMap.range (E t).1 = LinearMap.range A₂.1) := by
  choose A hA hiso using hJ
  choose P hP hreg hPA using hA
  choose T hT hinj hrange using hiso
  replace hreg : ∀ i, (P i).den (ψ i) ≠ 0 := hreg
  have hrange' : ∀ i, LinearMap.range (T i) = LinearMap.range ((P i).value (ψ i)).1 :=
    fun i => (hrange i).trans (by rw [hPA i])
  refine ⟨fun t => segment_isHolomorphicAt S c P hP (ψ := ψ) hreg t,
    fun t => segE T hT t, ⟨segEChart' T, fun t f => segE_compactRestriction hT t f⟩,
    fun t => segE_injective hT hinj t, fun t A₂ hA₂ => ?_⟩
  have hcross : ∀ P', IsNormalizedPresentation S c (B := segmentShape n k) (segmentReversal k)
      (segmentBlocks k π) P' → ∀ s, P'.den s • (segCentredFamily (ψ := ψ) P hreg).num s =
        (segCentredFamily (ψ := ψ) P hreg).den s • P'.num s :=
    fun P' hP' => normalizedPresentation_cross_eq_of_factors_eq S hε
      (segment_normalizingFactors_eq S c hL hE hperm)
      (segFamily_isNormalized S c P hP (segCenter ψ) (segCentred_ne (ψ := ψ) hreg)) hP'
  have hval := restrictedPresentation_value_eq (differentiable_segParam ψ)
    (segCentredFamily (ψ := ψ) P hreg) hcross (segCentredFamily_den_ne (ψ := ψ) P hreg t) hA₂
  rw [hval]
  exact segE_range (ψ := ψ) hT hinj P hreg hrange' t

/-! ### Transport to the shape of the target -/

theorem permutedShape_permutedShape_inv {N : ℕ} (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) :
    B = permutedShape (permutedShape B σ⁻¹) σ :=
  BlockShape.ext_of_size rfl fun j => by
    change B.size j = B.size ((σ⁻¹)⁻¹ (σ⁻¹ j))
    have h : (σ⁻¹)⁻¹ (σ⁻¹ j) = j := by simp
    rw [h]

omit [MeasurableSpace F] in
theorem permutedBlocks_permutedBlocks_inv_heq {N : ℕ} {B : BlockShape N} (π : Blocks F B)
    (σ : Equiv.Perm (Fin B.length)) :
    HEq π (permutedBlocks (B := permutedShape B σ⁻¹) σ (permutedBlocks σ⁻¹ π)) := by
  refine Function.hfunext rfl fun a a' haa => ?_
  obtain rfl := eq_of_heq haa
  change HEq (π a) (π ((σ⁻¹)⁻¹ (σ⁻¹ a)))
  have h : (σ⁻¹)⁻¹ (σ⁻¹ a) = a := by simp
  rw [h]

/-- The conclusion of the segment realization transports along an equality of shapes. -/
theorem segmentRealization_transport (c : Fˣ) {m : ℕ} {n k : Fin m → ℕ}
    {π : ∀ i, Block F (n i + 1)} {J : Blocks F (segmentBlockShape n k)}
    {B : BlockShape (∑ i, (k i + 1) * (n i + 1))} (w : Equiv.Perm (Fin B.length))
    (ρ : Blocks F B) (θ : (Fin m → ℂ) → Fin (segmentShape n k).length → ℂ)
    (lam : (Fin m → ℂ) → Fin B.length → ℂ) (hB : segmentShape n k = B)
    (hw : HEq (segmentReversal k) w) (hρ : HEq (segmentBlocks k π) ρ)
    (hlam : HEq θ lam)
    (h0 : (∀ t, IsHolomorphicAt (IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := segmentShape n k) (segmentReversal k)
        (segmentBlocks k π)) θ) t) ∧
    ∃ E : ∀ t : Fin m → ℂ, InducedMap (B := segmentBlockShape n k) J t
        (B' := permutedShape (segmentShape n k) (segmentReversal k))
        (permutedBlocks (B := segmentShape n k) (segmentReversal k) (segmentBlocks k π))
        (permutedParameter (B := segmentShape n k) (segmentReversal k) (θ t)),
      (∃ e : CompactChart F (segmentBlockShape n k) →ₗ[ℂ]
          CompactChart F (permutedShape (segmentShape n k) (segmentReversal k)),
        ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) ∧
      (∀ t, Function.Injective (E t).1) ∧
      (∀ t A₂, IsValueAt (IsRestrictedPresentation
        (IsNormalizedPresentation S c (B := segmentShape n k) (segmentReversal k)
          (segmentBlocks k π)) θ) t A₂ →
        LinearMap.range (E t).1 = LinearMap.range A₂.1)) :
    (∀ t, IsHolomorphicAt (IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := B) w ρ) lam) t) ∧
    ∃ E : ∀ t : Fin m → ℂ, InducedMap (B := segmentBlockShape n k) J t
        (B' := permutedShape B w) (permutedBlocks (B := B) w ρ)
        (permutedParameter (B := B) w (lam t)),
      (∃ e : CompactChart F (segmentBlockShape n k) →ₗ[ℂ] CompactChart F (permutedShape B w),
        ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) ∧
      (∀ t, Function.Injective (E t).1) ∧
      (∀ t A₂, IsValueAt (IsRestrictedPresentation
        (IsNormalizedPresentation S c (B := B) w ρ) lam) t A₂ →
        LinearMap.range (E t).1 = LinearMap.range A₂.1) := by
  subst hB
  cases hw
  cases hρ
  cases hlam
  exact h0

end Langlands.NormalizedIntertwining.Archimedean.Stages

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Stages

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)

/-- `SegmentRealizationFor F S` for the blocks `π_i` with a property `Q` (for instance generic or
tempered blocks): the realization of MW §I.8, p. 633, and §I.11, p. 640, with the extra
hypothesis that every `π_i` has the property `Q`. -/
def SegmentRealizationWith (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)
    (Q : ∀ {n : ℕ}, Block F n → Prop) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ Q (π i)) →
    ∀ J : Blocks F (segmentBlockShape n k),
    (∀ i, ∃ A, IsNormalizedValue S c
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      IsIsomorphicToRange (J i).gkRep (J i).gkLie
        (inducedRep
          (permutedBlocks (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun _ => π i)
          (permutedParameter (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)))
        (inducedLie
          (permutedBlocks (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun _ => π i)
          (permutedParameter (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)))
        A.1) →
    ∀ w' : Equiv.Perm (Fin (∑ i, (k i + 1))),
    let S₀ := segmentShape n k
    let SJ := segmentBlockShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' : (Fin m → ℂ) → Fin (permutedShape S₀ w'⁻¹).length → ℂ :=
      fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k t)
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam : (Fin m → ℂ) → Fin S₂.length → ℂ :=
      fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let S₃ := permutedShape S₂ w
    let wρ := permutedBlocks (B := S₂) w ρ
    let wlam : (Fin m → ℂ) → Fin S₃.length → ℂ := fun t => permutedParameter (B := S₂) w (lam t)
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    (∀ t, IsHolomorphicAt H₂ t) ∧
    ∃ E : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t),
      (∃ e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃,
        ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) ∧
      (∀ t, Function.Injective (E t).1) ∧
      (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E t).1 = LinearMap.range A₂.1)

/-- **The segment realization for blocks with unique Langlands parameters.** If the
`ε`-factors are entire in `s`, the pair factors do not depend on the order of the blocks and
the Langlands parameters of an irreducible admissible block with the property `Q` are unique up
to order, then `SegmentRealizationWith F S Q` holds. -/
theorem segmentRealizationWith_of_perm (Q : ∀ {n : ℕ}, Block F n → Prop)
    (hε : ∀ (c : Fˣ) xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hL : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hE : ∀ (c : Fˣ) (xs xs' ys ys' : List S.Param), xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys c z = S.pairEpsilon xs' ys' c z)
    (hperm : ∀ {n : ℕ} (b : Block F n), b.IsIrreducibleAdmissible → Q b →
      ∀ ds es : List S.Param, S.IsParameter b ds → S.IsParameter b es → ds.Perm es) :
    SegmentRealizationWith F S Q := by
  intro c m n k π hπ J hJ w' S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₂
  have h0 := segmentRealization_segParam S c (hε c) hL (hE c) n k π
    (fun i => hperm (π i) (hπ i).1 (hπ i).2) (segBase k) J hJ
  have hB : segmentShape n k = S₂ := permutedShape_permutedShape_inv (segmentShape n k) w'
  have hρ : HEq (segmentBlocks k π) ρ := permutedBlocks_permutedBlocks_inv_heq (segmentBlocks k π) w'
  have hlam : HEq (segParam (segBase k)) lam := heq_of_eq (funext fun t => funext fun j => by
    change segParam (segBase k) t j = segmentParameter k t ((w'⁻¹)⁻¹ (w'⁻¹ j))
    have h : (w'⁻¹)⁻¹ (w'⁻¹ j) = j := by simp
    rw [h]
    exact (congrFun (segmentParameter_eq_segParam t) j).symm)
  exact segmentRealization_transport S c (B := S₂) w ρ _ lam hB HEq.rfl hρ hlam h0


/-- **The segment realization for a parameter system with unique Langlands parameters.** -/
theorem segmentRealizationFor_of_perm
    (hε : ∀ (c : Fˣ) xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hL : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hE : ∀ (c : Fˣ) (xs xs' ys ys' : List S.Param), xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys c z = S.pairEpsilon xs' ys' c z)
    (hperm : ∀ {n : ℕ} (b : Block F n), b.IsIrreducibleAdmissible →
      ∀ ds es : List S.Param, S.IsParameter b ds → S.IsParameter b es → ds.Perm es) :
    SegmentRealizationFor F S := fun c m n k π hπ =>
  segmentRealizationWith_of_perm S (fun _ => True) hε hL hE (fun b hb _ => hperm b hb) c m n k π
    fun i => ⟨hπ i, trivial⟩

/-- **The segment realization with offsets.** The variant of `SegmentRealizationFor` for the
family along `t ↦ λ(t + c)`, `λ = segmentParameter k`, for an offset `c ∈ ℂ^m`, when the
image `J_i` is the image of a regular value of the normalized reversal of segment `i` at
`(k_i / 2 - j + c_i)_j`, and the Langlands parameters of the `π_i` are unique up to order. -/
theorem segmentRealization_of_perm_offset (c : Fˣ)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ)))
    (hL : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hE : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys c z = S.pairEpsilon xs' ys' c z)
    {m : ℕ} (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (hperm : ∀ i (ds es : List S.Param), S.IsParameter (π i) ds → S.IsParameter (π i) es →
      ds.Perm es)
    (off : Fin m → ℂ) (J : Blocks F (segmentBlockShape n k))
    (hJ : ∀ i, ∃ A, IsNormalizedValue S c
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ) + off i) A ∧
      IsIsomorphicToRange (J i).gkRep (J i).gkLie
        (inducedRep
          (permutedBlocks (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun _ => π i)
          (permutedParameter (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ) + off i))
        (inducedLie
          (permutedBlocks (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun _ => π i)
          (permutedParameter (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ) + off i))
        A.1)
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) :
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + off i
    let S₀ := segmentShape n k
    let SJ := segmentBlockShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' : (Fin m → ℂ) → Fin (permutedShape S₀ w'⁻¹).length → ℂ :=
      fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam : (Fin m → ℂ) → Fin S₂.length → ℂ :=
      fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let S₃ := permutedShape S₂ w
    let wρ := permutedBlocks (B := S₂) w ρ
    let wlam : (Fin m → ℂ) → Fin S₃.length → ℂ := fun t => permutedParameter (B := S₂) w (lam t)
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    (∀ t, IsHolomorphicAt H₂ t) ∧
    ∃ E : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t),
      (∃ e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃,
        ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) ∧
      (∀ t, Function.Injective (E t).1) ∧
      (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E t).1 = LinearMap.range A₂.1) := by
  intro μ S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₂
  let ψ : ∀ i, Fin (k i + 1) → ℂ := fun i j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ) + off i
  have h0 := segmentRealization_segParam S c hε hL hE n k π hperm ψ J hJ
  have hB : segmentShape n k = S₂ := permutedShape_permutedShape_inv (segmentShape n k) w'
  have hρ : HEq (segmentBlocks k π) ρ :=
    permutedBlocks_permutedBlocks_inv_heq (segmentBlocks k π) w'
  have hlam : HEq (segParam ψ) lam := heq_of_eq (funext fun t => funext fun j => by
    change segParam ψ t j = segmentParameter k (μ t) ((w'⁻¹)⁻¹ (w'⁻¹ j))
    have h : (w'⁻¹)⁻¹ (w'⁻¹ j) = j := by simp
    rw [h, segmentParameter_eq_segParam]
    obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k).surjective j
    rw [segParam_position, segParam_position]
    change ψ i a + t i = segBase k i a + (t i + off i)
    simp only [ψ, segBase]
    ring)
  exact segmentRealization_transport S c (B := S₂) w ρ _ lam hB HEq.rfl hρ hlam h0

end Langlands.NormalizedIntertwining.Archimedean
