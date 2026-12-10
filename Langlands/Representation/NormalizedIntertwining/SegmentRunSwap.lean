import Langlands.Representation.NormalizedIntertwining.RefinementTargetCast
import Langlands.Representation.NormalizedIntertwining.SegmentRunTransport

/-!
# The target embedding of a permutation of item blocks

For refined data `(B, S, δ, σloc, v, Q)` with item images `J = localImage …` and a permutation
`σ` of the coarse blocks, the target form of the refinement equivalence after the induced
inclusions (the form produced by the comparison of normalized operators on subblocks) is the
cast of `localImageEmbedding` for the `σ`-permuted data.
-/

noncomputable section


namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} T (S g))
  (σloc : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ)
  (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σloc g) (δ g)) id
    (permutedParameter (σloc g)))
  (σ : Equiv.Perm (Fin B.length))

set_option maxHeartbeats 200000 in
theorem localImage_permuted :
    localImage T (permutedShape B σ) (permutedRefinement B S σ) (fun i => δ (σ⁻¹ i))
        (fun i => σloc (σ⁻¹ i)) (fun i => v (σ⁻¹ i)) (fun i => Q (σ⁻¹ i)) =
      permutedBlocks σ (localImage T B S δ σloc v Q) :=
  rfl

/-- Equal refined data, blocks, inclusions and arguments give equal refined embeddings. -/
theorem refinementSource_inducedBlockMap_heq
    {C₁ C₂ : BlockShape N} (hC : C₁ = C₂)
    {S₁ : BlockRefinement C₁} {S₂ : BlockRefinement C₂} (hS : HEq S₁ S₂)
    {Y₁ : Blocks.{uF, max uF uV} T C₁} {Y₂ : Blocks.{uF, max uF uV} T C₂} (hY : HEq Y₁ Y₂)
    {δ₁ : ∀ g, Blocks.{uF, uV} T (S₁ g)} {δ₂ : ∀ g, Blocks.{uF, uV} T (S₂ g)} (hδ : HEq δ₁ δ₂)
    {v₁ : ∀ g, Fin (S₁ g).length → ℝ} {v₂ : ∀ g, Fin (S₂ g).length → ℝ} (hv : HEq v₁ v₂)
    {μ₁ : Fin C₁.length → ℂ} {μ₂ : Fin C₂.length → ℂ} (hμ : HEq μ₁ μ₂)
    {e₁ : ∀ g, letI := T.topology; Y₁ g ≅ T.twistedProductInduced (S₁ g) (δ₁ g) (v₁ g)}
    {e₂ : ∀ g, letI := T.topology; Y₂ g ≅ T.twistedProductInduced (S₂ g) (δ₂ g) (v₂ g)}
    (he : HEq e₁ e₂)
    {J₁ : Blocks.{uF, max uF uV} T C₁} {J₂ : Blocks.{uF, max uF uV} T C₂} (hJ : HEq J₁ J₂)
    {ι₁ : ∀ g, letI := T.topology; (J₁ g).representation.IntertwiningMap (Y₁ g).representation}
    {ι₂ : ∀ g, letI := T.topology; (J₂ g).representation.IntertwiningMap (Y₂ g).representation}
    (hι : HEq ι₁ ι₂) {x₁ : induced T C₁ J₁ μ₁} {x₂ : induced T C₂ J₂ μ₂} (hx : HEq x₁ x₂) :
    HEq (refinementSourceEquiv T C₁ S₁ Y₁ δ₁ v₁ μ₁ e₁
        (inducedBlockMap (B := C₁) (π := J₁) (π' := Y₁) ι₁ μ₁ x₁))
      (refinementSourceEquiv T C₂ S₂ Y₂ δ₂ v₂ μ₂ e₂
        (inducedBlockMap (B := C₂) (π := J₂) (π' := Y₂) ι₂ μ₂ x₂)) := by
  subst hC
  cases hS
  cases hY
  cases hδ
  cases hv
  cases hμ
  cases he
  cases hJ
  cases hι
  cases hx
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- The target form of the refinement equivalence after the induced inclusions of the item
images is, up to the cast to the permuted refined datum, the refined embedding of the
`σ`-permuted item images (`localImageEmbedding` for the permuted data). -/
theorem refinementTargetEquiv_localImage_heq (t : Fin B.length → ℂ)
    (x : induced T (permutedShape B σ) (permutedBlocks σ (localImage T B S δ σloc v Q))
      (permutedParameter σ t))
    (x' : induced T (permutedShape B σ)
      (localImage T (permutedShape B σ) (permutedRefinement B S σ) (fun i => δ (σ⁻¹ i))
        (fun i => σloc (σ⁻¹ i)) (fun i => v (σ⁻¹ i)) (fun i => Q (σ⁻¹ i)))
      (permutedParameter σ t)) (hx : HEq x x') :
    HEq (refinementTargetEquiv.{uF, max uF uV} T B (blockDiagonalRefinement B S σloc) σ
        (refinedBlocks T B (blockDiagonalRefinement B S σloc)
          (fun g => permutedBlocks (σloc g) (δ g)) (permutedOffsets B S σloc v))
        (fun g => permutedBlocks (σloc g) (δ g)) (permutedOffsets B S σloc v) t
        (fun _ => Iso.refl _)
        (inducedBlockMap (B := permutedShape B σ)
          (π := permutedBlocks σ (localImage T B S δ σloc v Q))
          (π' := permutedBlocks σ (refinedBlocks T B (blockDiagonalRefinement B S σloc)
            (fun g => permutedBlocks (σloc g) (δ g)) (permutedOffsets B S σloc v)))
          (fun i => localImageIncl T B S δ σloc v Q (σ⁻¹ i)) (permutedParameter σ t) x))
      (refinementSourceEquiv T (permutedShape B σ)
        (blockDiagonalRefinement (permutedShape B σ) (permutedRefinement B S σ)
          (fun i => σloc (σ⁻¹ i)))
        (refinedBlocks T (permutedShape B σ)
          (blockDiagonalRefinement (permutedShape B σ) (permutedRefinement B S σ)
            (fun i => σloc (σ⁻¹ i)))
          (fun g => permutedBlocks (σloc (σ⁻¹ g)) (δ (σ⁻¹ g)))
          (permutedOffsets (permutedShape B σ) (permutedRefinement B S σ)
            (fun i => σloc (σ⁻¹ i)) (fun i => v (σ⁻¹ i))))
        (fun g => permutedBlocks (σloc (σ⁻¹ g)) (δ (σ⁻¹ g)))
        (permutedOffsets (permutedShape B σ) (permutedRefinement B S σ)
          (fun i => σloc (σ⁻¹ i)) (fun i => v (σ⁻¹ i)))
        (permutedParameter σ t) (fun _ => Iso.refl _)
        (inducedBlockMap (B := permutedShape B σ)
          (π := localImage T (permutedShape B σ) (permutedRefinement B S σ)
            (fun i => δ (σ⁻¹ i)) (fun i => σloc (σ⁻¹ i)) (fun i => v (σ⁻¹ i))
            (fun i => Q (σ⁻¹ i)))
          (π' := refinedBlocks T (permutedShape B σ)
            (blockDiagonalRefinement (permutedShape B σ) (permutedRefinement B S σ)
              (fun i => σloc (σ⁻¹ i)))
            (fun g => permutedBlocks (σloc (σ⁻¹ g)) (δ (σ⁻¹ g)))
            (permutedOffsets (permutedShape B σ) (permutedRefinement B S σ)
              (fun i => σloc (σ⁻¹ i)) (fun i => v (σ⁻¹ i))))
          (fun g => localImageIncl T (permutedShape B σ) (permutedRefinement B S σ)
            (fun i => δ (σ⁻¹ i)) (fun i => σloc (σ⁻¹ i)) (fun i => v (σ⁻¹ i))
            (fun i => Q (σ⁻¹ i)) g)
          (permutedParameter σ t) x')) := by
  rw [refinementTargetEquiv_eq_inducedCast.{uF, max uF uV}]
  refine (inducedCast_heq.{uF, max uF uV} T _ _ _ _).trans ?_
  refine refinementSource_inducedBlockMap_heq.{uF, max uF uV} T ?hC ?hS ?hY ?hδ ?hv ?hμ ?he ?hJ ?hι hx
  case hC => rfl
  case hS => exact HEq.rfl
  case hY => exact HEq.rfl
  case hδ => exact HEq.rfl
  case hv => exact HEq.rfl
  case hμ => exact HEq.rfl
  case he => exact HEq.rfl
  case hJ => exact heq_of_eq (localImage_permuted.{uF, uV} T B S δ σloc v Q σ).symm
  case hι => exact HEq.rfl

section Arrangement

variable {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := T.topology;
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks T n π x)
    (permutedBlocks Fin.revPerm (itemBlocks T n π x)) id (permutedParameter Fin.revPerm))
  {A A' : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A) (hA' : IsArrangement k A')
  (τ : Equiv.Perm (Fin A.length)) (hl : A'.length = A.length)
  (hget : ∀ i : Fin A'.length, A'[i] = A[τ⁻¹ (Fin.cast hl i)])

include hget in
set_option maxHeartbeats 1000000 in
/-- The embedding of the item images of `A'` is that of the `τ`-permuted item images of `A`,
when the items of `A'` are those of `A` permuted by `τ`. -/
theorem arr_localImageEmbedding_heq (μ' : Fin A'.length → ℂ) (μ : Fin A.length → ℂ)
    (hμ : HEq μ' (permutedParameter (B := arrShape n hA) τ μ))
    (x' : induced T (arrShape n hA')
      (localImage T (arrShape n hA') (arrRefinement n hA') (arrBlocks T n k π hA')
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA') (fun g => Qi A'[g])) μ')
    (x : induced T (permutedShape (arrShape n hA) τ)
      (localImage T (permutedShape (arrShape n hA) τ)
        (permutedRefinement (arrShape n hA) (arrRefinement n hA) τ)
        (fun i => arrBlocks T n k π hA (τ⁻¹ i)) (fun i => (fun g : Fin (arrShape n hA).length =>
          (Fin.revPerm : Equiv.Perm (Fin (arrRefinement n hA g).length))) (τ⁻¹ i))
        (fun i => arrSourceOffsets n k hA (τ⁻¹ i)) (fun i => (fun g : Fin (arrShape n hA).length => Qi A[g]) (τ⁻¹ i)))
      (permutedParameter (B := arrShape n hA) τ μ))
    (hx : HEq x' x) :
    HEq (localImageEmbedding.{uF, uV} T (arrShape n hA') (arrRefinement n hA')
        (arrBlocks T n k π hA') (fun _ => Fin.revPerm) (arrSourceOffsets n k hA')
        (fun g => Qi A'[g]) μ' x')
      (localImageEmbedding.{uF, uV} T (permutedShape (arrShape n hA) τ)
        (permutedRefinement (arrShape n hA) (arrRefinement n hA) τ)
        (fun i => arrBlocks T n k π hA (τ⁻¹ i)) (fun i => (fun g : Fin (arrShape n hA).length =>
          (Fin.revPerm : Equiv.Perm (Fin (arrRefinement n hA g).length))) (τ⁻¹ i))
        (fun i => arrSourceOffsets n k hA (τ⁻¹ i)) (fun i => (fun g : Fin (arrShape n hA).length => Qi A[g]) (τ⁻¹ i))
        (permutedParameter (B := arrShape n hA) τ μ) x) := by
  refine localImageEmbedding_heq.{uF, uV} T ?hB ?hS ?hδ ?hσ ?hv ?hQ hμ hx
  case hB => exact arrShape_eq_permuted τ hl hget n k hA hA'
  case hS => exact itemwise_heq τ hl hget (itemShape n)
  case hδ => exact itemwise_heq τ hl hget (itemBlocks T n π)
  case hσ =>
    exact itemwise_heq τ hl hget (fun x => (Fin.revPerm : Equiv.Perm (Fin (itemShape n x).length)))
  case hv => exact itemwise_heq τ hl hget (itemSourceOffsets n)
  case hQ => exact itemwise_heq τ hl hget Qi

include hget in
theorem arr_localImage_heq :
    HEq (localImage T (arrShape n hA') (arrRefinement n hA') (arrBlocks T n k π hA')
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA') (fun g => Qi A'[g]))
      (localImage T (permutedShape (arrShape n hA) τ)
        (permutedRefinement (arrShape n hA) (arrRefinement n hA) τ)
        (fun i => arrBlocks T n k π hA (τ⁻¹ i)) (fun i => (fun g : Fin (arrShape n hA).length =>
          (Fin.revPerm : Equiv.Perm (Fin (arrRefinement n hA g).length))) (τ⁻¹ i))
        (fun i => arrSourceOffsets n k hA (τ⁻¹ i)) (fun i => (fun g : Fin (arrShape n hA).length => Qi A[g]) (τ⁻¹ i))) :=
  itemwise_heq τ hl hget (fun x => blockImage T (itemShape n x) (itemBlocks T n π x) Fin.revPerm
    (itemSourceOffsets n x) (Qi x))

include hget in
theorem arrCentre_heq (t : Fin m → ℂ) :
    HEq (arrCentre (A := A') k t) (permutedParameter (B := arrShape n hA) τ (arrCentre (A := A) k t)) :=
  itemwise_heq τ hl hget
    (fun x => t x.1 + (((k x.1 : ℝ) / 2 - ((x.2.1 + x.2.2 : ℕ) : ℝ) / 2 : ℝ) : ℂ))

include hget in
set_option maxHeartbeats 1000000 in
theorem arr_permutedBlocks_localImage_heq :
    HEq (permutedBlocks (B := arrShape n hA) τ (localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]))) (localImage T (arrShape n hA') (arrRefinement n hA') (arrBlocks T n k π hA')
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA') (fun g => Qi A'[g])) := by
  refine Function.hfunext (congrArg Fin hl.symm) fun i i' hii' => ?_
  have hi' : i' = Fin.cast hl.symm i := Fin.ext ((Fin.heq_ext_iff hl.symm).mp hii').symm
  subst hi'
  have h := hget (Fin.cast hl.symm i)
  have hc : Fin.cast hl (Fin.cast hl.symm i) = i := Fin.ext rfl
  simp only [hc] at h
  exact heq_app_of_eq (fun x => blockImage T (itemShape n x) (itemBlocks T n π x) Fin.revPerm
    (itemSourceOffsets n x) (Qi x)) h.symm

include hget in
theorem exists_arr_elem_of_permuted (t : Fin m → ℂ)
    (x : induced T (permutedShape (arrShape n hA) τ) (permutedBlocks (B := arrShape n hA) τ (localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])))
      (permutedParameter (B := arrShape n hA) τ (arrCentre k t))) :
    ∃ x'' : induced T (arrShape n hA') (localImage T (arrShape n hA') (arrRefinement n hA') (arrBlocks T n k π hA')
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA') (fun g => Qi A'[g])) (arrCentre k t), HEq x x'' :=
  exists_heq_induced T (arrShape_eq_permuted τ hl hget n k hA hA').symm
    (arr_permutedBlocks_localImage_heq.{uF, uV} T n k π Qi hA hA' τ hl hget)
    (arrCentre_heq n k hA τ hl hget t).symm x

include hget in
theorem exists_permuted_elem_of_arr (t : Fin m → ℂ)
    (x'' : induced T (arrShape n hA') (localImage T (arrShape n hA') (arrRefinement n hA') (arrBlocks T n k π hA')
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA') (fun g => Qi A'[g])) (arrCentre k t)) :
    ∃ x : induced T (permutedShape (arrShape n hA) τ) (permutedBlocks (B := arrShape n hA) τ (localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])))
      (permutedParameter (B := arrShape n hA) τ (arrCentre k t)), HEq x x'' := by
  obtain ⟨x, h⟩ := exists_heq_induced T (arrShape_eq_permuted τ hl hget n k hA hA')
    (arr_permutedBlocks_localImage_heq.{uF, uV} T n k π Qi hA hA' τ hl hget).symm
    (arrCentre_heq n k hA τ hl hget t) x''
  exact ⟨x, h.symm⟩

include hget in
/-- Functions on the item positions of `A` (permuted by `τ`) and of `A'` that are item-wise the
same function `G` agree. -/
theorem pointwise_itemwise_heq {β : (Fin m × ℕ × ℕ) → Sort uW} (G : ∀ x, β x)
    {γ : Fin A.length → Sort uW} {γ' : Fin A'.length → Sort uW} (f : ∀ i, γ i) (f' : ∀ i, γ' i)
    (hf : ∀ i, HEq (f i) (G A[τ⁻¹ i])) (hf' : ∀ i, HEq (f' i) (G A'[i])) : HEq f f' := by
  refine Function.hfunext (congrArg Fin hl.symm) fun i i' hii' => ?_
  have hi' : i' = Fin.cast hl.symm i := Fin.ext ((Fin.heq_ext_iff hl.symm).mp hii').symm
  subst hi'
  have h := hget (Fin.cast hl.symm i)
  have hc : Fin.cast hl (Fin.cast hl.symm i) = i := Fin.ext rfl
  simp only [hc] at h
  exact (hf i).trans ((heq_app_of_eq G h.symm).trans (hf' _).symm)

include hget in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- The target form of the item permutation at the item centres is the refined embedding of
the item images of `A'`. -/
theorem arr_target_heq (t : Fin m → ℂ)
    (x : induced T (permutedShape (arrShape n hA) τ) (permutedBlocks (B := arrShape n hA) τ (localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])))
      (permutedParameter (B := arrShape n hA) τ (arrCentre k t)))
    (x'' : induced T (arrShape n hA') (localImage T (arrShape n hA') (arrRefinement n hA') (arrBlocks T n k π hA')
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA') (fun g => Qi A'[g])) (arrCentre k t)) (hx : HEq x x'') :
    HEq (refinementTargetEquiv.{uF, max uF uV} T (arrShape n hA) (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)) τ
        (refinedBlocks T (arrShape n hA) (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)) (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks T n k π hA g)) (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA))) (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks T n k π hA g)) (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA))
        (arrCentre k t) (fun _ => Iso.refl _)
        (inducedBlockMap (B := permutedShape (arrShape n hA) τ)
          (π := permutedBlocks (B := arrShape n hA) τ (localImage T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])))
          (π' := permutedBlocks (B := arrShape n hA) τ
            (refinedBlocks T (arrShape n hA) (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)) (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks T n k π hA g)) (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA))))
          (fun i => localImageIncl T (arrShape n hA) (arrRefinement n hA) (arrBlocks T n k π hA)
            (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])
            ((show Equiv.Perm (Fin (arrShape n hA).length) from τ)⁻¹ i))
          (permutedParameter (B := arrShape n hA) τ (arrCentre k t)) x))
      (refinementSourceEquiv.{uF, max uF uV} T (arrShape n hA') (blockDiagonalRefinement (arrShape n hA') (arrRefinement n hA') (fun _ => Fin.revPerm))
        (refinedBlocks T (arrShape n hA') (blockDiagonalRefinement (arrShape n hA') (arrRefinement n hA') (fun _ => Fin.revPerm)) (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks T n k π hA' g)) (permutedOffsets (arrShape n hA') (arrRefinement n hA') (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA'))) (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks T n k π hA' g)) (permutedOffsets (arrShape n hA') (arrRefinement n hA') (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA'))
        (arrCentre k t) (fun _ => Iso.refl _)
        (inducedBlockMap (B := arrShape n hA') (π := (localImage T (arrShape n hA') (arrRefinement n hA') (arrBlocks T n k π hA')
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA') (fun g => Qi A'[g])))
          (π' := refinedBlocks T (arrShape n hA') (blockDiagonalRefinement (arrShape n hA') (arrRefinement n hA') (fun _ => Fin.revPerm)) (fun g => permutedBlocks ((fun _ => Fin.revPerm) g) (arrBlocks T n k π hA' g)) (permutedOffsets (arrShape n hA') (arrRefinement n hA') (fun _ => Fin.revPerm)
        (arrSourceOffsets n k hA')))
          (localImageIncl T (arrShape n hA') (arrRefinement n hA') (arrBlocks T n k π hA')
            (fun _ => Fin.revPerm) (arrSourceOffsets n k hA') (fun g => Qi A'[g]))
          (arrCentre k t) x'')) := by
  have hex := exists_heq_induced T rfl
    (heq_of_eq (localImage_permuted.{uF, uV} T (arrShape n hA) (arrRefinement n hA)
      (arrBlocks T n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA)
      (fun g => Qi A[g]) τ).symm) HEq.rfl x
  refine (refinementTargetEquiv_localImage_heq.{uF, uV} T (arrShape n hA) (arrRefinement n hA)
    (arrBlocks T n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]) τ
    (arrCentre k t) x hex.choose hex.choose_spec).trans ?_
  refine refinementSource_inducedBlockMap_heq.{uF, max uF uV} T ?hC ?hS ?hY ?hδ ?hv ?hμ ?he ?hJ ?hι
    (hex.choose_spec.symm.trans hx)
  case hC =>
    exact (arrShape_eq_permuted τ hl hget n k hA hA').symm
  case hS =>
    exact pointwise_itemwise_heq τ hl hget (fun x => permutedShape (itemShape n x) Fin.revPerm)
      _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  case hY =>
    exact pointwise_itemwise_heq τ hl hget
      (fun x => T.twistedProductInduced (permutedShape (itemShape n x) Fin.revPerm)
        (permutedBlocks Fin.revPerm (itemBlocks T n π x))
        (fun j => itemSourceOffsets n x (Fin.revPerm⁻¹ j))) _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  case hδ =>
    exact pointwise_itemwise_heq τ hl hget
      (fun x => permutedBlocks Fin.revPerm (itemBlocks T n π x)) _ _ (fun _ => HEq.rfl)
      (fun _ => HEq.rfl)
  case hv =>
    exact pointwise_itemwise_heq τ hl hget
      (fun x => fun j : Fin (permutedShape (itemShape n x) Fin.revPerm).length =>
        itemSourceOffsets n x (Fin.revPerm⁻¹ j)) _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  case hμ =>
    exact (arrCentre_heq n k hA τ hl hget t).symm
  case he =>
    exact pointwise_itemwise_heq τ hl hget
      (fun x => letI := T.topology
        Iso.refl (T.twistedProductInduced (permutedShape (itemShape n x) Fin.revPerm)
          (permutedBlocks Fin.revPerm (itemBlocks T n π x))
          (fun j => itemSourceOffsets n x (Fin.revPerm⁻¹ j)))) _ _ (fun _ => HEq.rfl)
      (fun _ => HEq.rfl)
  case hJ =>
    exact pointwise_itemwise_heq τ hl hget
      (fun x => blockImage T (itemShape n x) (itemBlocks T n π x) Fin.revPerm
        (itemSourceOffsets n x) (Qi x)) _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  case hι =>
    exact pointwise_itemwise_heq τ hl hget
      (fun x => blockImageIncl T (itemShape n x) (itemBlocks T n π x) Fin.revPerm
        (itemSourceOffsets n x) (Qi x)) _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

end Arrangement

end Langlands.NormalizedIntertwining
