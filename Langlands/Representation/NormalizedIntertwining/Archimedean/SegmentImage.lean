import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentHolomorphy

/-!
# The induced image of the reversal inside segments

The maps `E(t) : I(J, t) → I(wπ, wλ(t))` are induced from embeddings `J_i → I(w_i π_i, w_i ψ_i)`
of the segment images, where `λ(t) = segParam ψ t`. They are maps of `(𝔤, K)`-modules, injective,
and given by one map on the compact charts. Their image is that of the reversal inside segments
at `λ(t)`. See the paired Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F]

/-! ### Maps of `(𝔤, K)`-modules between spaces of `K`-finite functions -/

section KFiniteMap

variable {n : ℕ} {V₁ V₂ : Submodule ℂ (Langlands.GeneralLinear n F → ℂ)}
  {h₁s : ∀ f ∈ V₁, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f}
  {h₁K : ∀ k ∈ unitaryCompact F n, ∀ f ∈ V₁,
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k f ∈ V₁}
  {h₁X : ∀ (X : Matrix (Fin n) (Fin n) F), ∀ f ∈ V₁, rightDerivative (matrixModel F n) X f ∈ V₁}
  {h₂s : ∀ f ∈ V₂, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f}
  {h₂K : ∀ k ∈ unitaryCompact F n, ∀ f ∈ V₂,
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k f ∈ V₂}
  {h₂X : ∀ (X : Matrix (Fin n) (Fin n) F), ∀ f ∈ V₂, rightDerivative (matrixModel F n) X f ∈ V₂}
  {A : kFiniteFunctions V₁ (unitaryCompact F n) →ₗ[ℂ] kFiniteFunctions V₂ (unitaryCompact F n)}

include h₁s h₁X h₂s h₂X in
/-- A map of `(𝔤, K)`-modules of `K`-finite functions commutes with right translation by `K`. -/
theorem kFiniteMap_rightTranslation
    (hA : A ∈ HarishChandraPair.coefficientIntertwiners (kFiniteRep V₁ h₁K)
      (kFiniteLie V₁ h₁s h₁K h₁X) (kFiniteRep V₂ h₂K) (kFiniteLie V₂ h₂s h₂K h₂X))
    (f : kFiniteFunctions V₁ (unitaryCompact F n)) {k : Langlands.GeneralLinear n F}
    (hk : k ∈ unitaryCompact F n) :
    ((A ⟨_, rightTranslation_mem_kFiniteFunctions V₁ _ h₁K f.2 hk⟩ :
        kFiniteFunctions V₂ (unitaryCompact F n)) : Langlands.GeneralLinear n F → ℂ) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k (A f) := by
  let k' : Matrix.unitaryGroup (Fin n) F := ⟨(k : Matrix (Fin n) (Fin n) F), hk⟩
  have hk' : (Unitary.toUnits k' : Langlands.GeneralLinear n F) = k := Units.ext rfl
  have h := (HarishChandraPair.mem_coefficientIntertwiners.mp hA).1 k' f
  have h1 : (kFiniteRep V₁ h₁K k' f : kFiniteFunctions V₁ (unitaryCompact F n)) =
      ⟨_, rightTranslation_mem_kFiniteFunctions V₁ _ h₁K f.2 hk⟩ :=
    Subtype.ext (by rw [kFiniteRep_apply_coe, hk'])
  rw [h1] at h
  rw [h]
  change (kFiniteRep _ _ k' (A f) : Langlands.GeneralLinear n F → ℂ) = _
  rw [kFiniteRep_apply_coe, hk']

include h₁K h₂K in
/-- A map of `(𝔤, K)`-modules of `K`-finite functions commutes with right derivatives. -/
theorem kFiniteMap_rightDerivative
    (hA : A ∈ HarishChandraPair.coefficientIntertwiners (kFiniteRep V₁ h₁K)
      (kFiniteLie V₁ h₁s h₁K h₁X) (kFiniteRep V₂ h₂K) (kFiniteLie V₂ h₂s h₂K h₂X))
    (f : kFiniteFunctions V₁ (unitaryCompact F n)) (X : Matrix (Fin n) (Fin n) F) :
    ((A ⟨_, ⟨h₁X X f f.2.1, rightDerivative_mem_kFiniteVectors V₁ _ h₁s h₁K f.2 X⟩⟩ :
        kFiniteFunctions V₂ (unitaryCompact F n)) : Langlands.GeneralLinear n F → ℂ) =
      rightDerivative (matrixModel F n) X (A f) := by
  have h := (HarishChandraPair.mem_coefficientIntertwiners.mp hA).2 (1 ⊗ₜ X) f
  have h1 : (kFiniteLie V₁ h₁s h₁K h₁X (1 ⊗ₜ X) f : kFiniteFunctions V₁ (unitaryCompact F n)) =
      ⟨_, ⟨h₁X X f f.2.1, rightDerivative_mem_kFiniteVectors V₁ _ h₁s h₁K f.2 X⟩⟩ :=
    Subtype.ext (kFiniteLie_one_tmul_apply_coe _ _ _ _ X f)
  rw [h1] at h
  rw [h]
  exact kFiniteLie_one_tmul_apply_coe _ _ _ _ X (A f)

variable (A) in
/-- A linear map out of a space of `K`-finite functions, extended linearly to all functions. -/
noncomputable def kFiniteMapExtend :
    (Langlands.GeneralLinear n F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear n F → ℂ) :=
  LeviTensor.extendLinear (kFiniteFunctions V₁ (unitaryCompact F n))
    ((kFiniteFunctions V₂ (unitaryCompact F n)).subtype ∘ₗ A)

theorem kFiniteMapExtend_apply {f : Langlands.GeneralLinear n F → ℂ}
    (hf : f ∈ kFiniteFunctions V₁ (unitaryCompact F n)) : kFiniteMapExtend A f = A ⟨f, hf⟩ :=
  LeviTensor.extendLinear_apply_of_mem _ _ hf

theorem kFiniteMapExtend_mem {f : Langlands.GeneralLinear n F → ℂ}
    (hf : f ∈ kFiniteFunctions V₁ (unitaryCompact F n)) :
    kFiniteMapExtend A f ∈ kFiniteFunctions V₂ (unitaryCompact F n) := by
  rw [kFiniteMapExtend_apply hf]
  exact (A ⟨f, hf⟩).2

include h₁s h₁X h₂s h₂X in
theorem kFiniteMapExtend_rightTranslation
    (hA : A ∈ HarishChandraPair.coefficientIntertwiners (kFiniteRep V₁ h₁K)
      (kFiniteLie V₁ h₁s h₁K h₁X) (kFiniteRep V₂ h₂K) (kFiniteLie V₂ h₂s h₂K h₂X))
    {f : Langlands.GeneralLinear n F → ℂ} (hf : f ∈ kFiniteFunctions V₁ (unitaryCompact F n))
    {k : Langlands.GeneralLinear n F} (hk : k ∈ unitaryCompact F n) :
    kFiniteMapExtend A (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k f) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k (kFiniteMapExtend A f) := by
  rw [kFiniteMapExtend_apply (rightTranslation_mem_kFiniteFunctions V₁ _ h₁K hf hk),
    kFiniteMapExtend_apply hf]
  exact kFiniteMap_rightTranslation hA ⟨f, hf⟩ hk

include h₁K h₂K in
theorem kFiniteMapExtend_rightDerivative
    (hA : A ∈ HarishChandraPair.coefficientIntertwiners (kFiniteRep V₁ h₁K)
      (kFiniteLie V₁ h₁s h₁K h₁X) (kFiniteRep V₂ h₂K) (kFiniteLie V₂ h₂s h₂K h₂X))
    {f : Langlands.GeneralLinear n F → ℂ} (hf : f ∈ kFiniteFunctions V₁ (unitaryCompact F n))
    (X : Matrix (Fin n) (Fin n) F) :
    kFiniteMapExtend A (rightDerivative (matrixModel F n) X f) =
      rightDerivative (matrixModel F n) X (kFiniteMapExtend A f) := by
  rw [kFiniteMapExtend_apply ⟨h₁X X f hf.1, rightDerivative_mem_kFiniteVectors V₁ _ h₁s h₁K hf X⟩,
    kFiniteMapExtend_apply hf]
  exact kFiniteMap_rightDerivative hA ⟨f, hf⟩ X

end KFiniteMap

/-! ### Transport of induced spaces -/

theorem inducedKFinite_congr {N : ℕ} {B₁ B₂ : BlockShape N} {π₁ : Blocks F B₁}
    {π₂ : Blocks F B₂} {s₁ : Fin B₁.length → ℂ} {s₂ : Fin B₂.length → ℂ} (hB : B₁ = B₂)
    (hπ : HEq π₁ π₂) (hs : HEq s₁ s₂) : inducedKFinite π₁ s₁ = inducedKFinite π₂ s₂ := by
  subst hB
  cases hπ
  cases hs
  rfl

/-- Compact charts of equal shapes. -/
def castChart {N : ℕ} {B₁ B₂ : BlockShape N} (hB : B₁ = B₂) :
    CompactChart F B₁ ≃ₗ[ℂ] CompactChart F B₂ := by
  subst hB
  exact LinearEquiv.refl ℂ _

theorem castChart_slice {N : ℕ} {B₁ B₂ : BlockShape N} (hB : B₁ = B₂)
    {s₁ : Fin B₁.length → ℂ} {s₂ : Fin B₂.length → ℂ} (hs : HEq s₁ s₂)
    (f : Langlands.GeneralLinear N F → ℂ) :
    castChart hB (fun κ : unitaryCompact F N => slice B₁ s₁ f κ) =
      fun κ : unitaryCompact F N => slice B₂ s₂ f κ := by
  subst hB
  cases hs
  rfl

theorem smooth_of_mem_inducedSpace {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    {s : Fin B.length → ℂ} {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedSpace π s) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f :=
  hf.1

theorem unipotent_of_mem_inducedSpace {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    {s : Fin B.length → ℂ} {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedSpace π s)
    {u : Langlands.GeneralLinear N F} (hu : u ∈ B.unipotentSubgroup F)
    (g : Langlands.GeneralLinear N F) : f (u * g) = f g :=
  (hf.2 []).1 u hu g

/-! ### The induced embedding -/

section Embedding

variable {m : ℕ} {n k : Fin m → ℕ} {π : ∀ i, Block F (n i + 1)}
  {J : Blocks F (segmentBlockShape n k)} {ψ : ∀ i, Fin (k i + 1) → ℂ}

variable (ψ) in
/-- The parameter of the reversed refinement along the segment parameter, relative to the twist
`t`, is the reversed base vector of each segment. -/
theorem segRevParam_segParam (t : Fin m → ℂ) (i : Fin m) :
    (fun a => segRevParam (segParam ψ t)
        ((segmentBlockShape n k).flattenBlockEquiv (segRef' n k) ⟨i, a⟩) - t i) =
      permutedParameter Fin.revPerm (ψ i) := by
  have h := segRevParam_sub (n := n) (segCenter ψ) (segParam ψ t) i
  rw [segZ_segParam, segU_segParam] at h
  exact h

variable (T : ∀ i, (J i).KFinite →ₗ[ℂ]
  inducedKFinite (segInner' n k π i) (permutedParameter Fin.revPerm (ψ i)))

/-- The embeddings of the segment images, extended to all functions. -/
noncomputable def segTE (i : Fin m) :
    (Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ) :=
  kFiniteMapExtend (T i)

variable {T}
variable (hT : ∀ i, T i ∈ HarishChandraPair.coefficientIntertwiners (J i).gkRep (J i).gkLie
  (inducedRep (segInner' n k π i) (permutedParameter Fin.revPerm (ψ i)))
  (inducedLie (segInner' n k π i) (permutedParameter Fin.revPerm (ψ i))))

theorem segTE_apply (i : Fin m) {v : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ}
    (hv : v ∈ (J i).KFinite) : segTE T i v = T i ⟨v, hv⟩ :=
  kFiniteMapExtend_apply hv

theorem segTE_mem (i : Fin m)
    {v : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ}
    (hv : v ∈ (J i).KFinite) :
    segTE T i v ∈ inducedKFinite (segInner' n k π i) (permutedParameter Fin.revPerm (ψ i)) :=
  kFiniteMapExtend_mem hv

include hT in
theorem segTE_rightTranslation (i : Fin m)
    {v : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ}
    (hv : v ∈ (J i).KFinite) {g : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F}
    (hg : g ∈ unitaryCompact F ((segmentBlockShape n k).size i)) :
    segTE T i (Whittaker.rightTranslation ℂ _ g v) =
      Whittaker.rightTranslation ℂ _ g (segTE T i v) :=
  kFiniteMapExtend_rightTranslation (hT i) hv hg

include hT in
theorem segTE_rightDerivative (i : Fin m)
    {v : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ}
    (hv : v ∈ (J i).KFinite) (X : Matrix (Fin ((segmentBlockShape n k).size i))
      (Fin ((segmentBlockShape n k).size i)) F) :
    segTE T i (rightDerivative (matrixModel F _) X v) =
      rightDerivative (matrixModel F _) X (segTE T i v) :=
  kFiniteMapExtend_rightDerivative (hT i) hv X

include hT in
/-- The induced embedding lands in the induced space of the permuted segment shape. -/
theorem segE_mem (t : Fin m → ℂ) {h : Langlands.GeneralLinear _ F → ℂ}
    (hh : h ∈ inducedKFinite J t) :
    stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T)) h ∈
      inducedKFinite (B := permutedShape (segmentShape n k) (segmentReversal k))
        (permutedBlocks (segmentReversal k) (segmentBlocks k π))
        (permutedParameter (segmentReversal k) (segParam ψ t)) := by
  have h1 := stageMap_coarse_mem_inducedKFinite (J := J) (t := t) (D := segRef' n k)
    (ρ := segInner' n k π) (s := segRevParam (segParam ψ t)) (T := segTE T)
    (fun i v hv => by
      have he := segRevParam_segParam (n := n) (k := k) ψ t i
      exact (congrArg (fun s => segTE T i v ∈ inducedSpace (segInner' n k π i) s) he).mpr
        (segTE_mem i hv).1)
    (fun i v hv g hg => segTE_rightTranslation hT i hv hg)
    (fun i v hv X => segTE_rightDerivative hT i hv X) hh
  rw [inducedKFinite_congr (flatten_segRef' n k) (segInner'_heq π) HEq.rfl] at h1
  exact h1

theorem slice_mem_prodSpan_kFinite {t : Fin m → ℂ} {v : Langlands.GeneralLinear _ F → ℂ}
    (hv : v ∈ inducedKFinite J t) {κ : Langlands.GeneralLinear _ F}
    (hκ : κ ∈ unitaryCompact F _) :
    slice (segmentBlockShape n k) t v κ ∈ RealLeviProducts.prodSpan fun i => (J i).KFinite := by
  have h := slice_mem_kFiniteLeviProduct (⟨v, hv⟩ : inducedKFinite J t) ⟨κ, hκ⟩
  rw [kFiniteLeviProduct_eq_productSpan] at h
  exact h

variable (T) in
/-- The linear map underlying `E(t)`. -/
noncomputable def segEMap (t : Fin m → ℂ) :
    inducedKFinite J t →ₗ[ℂ]
      inducedKFinite (B := permutedShape (segmentShape n k) (segmentReversal k))
        (permutedBlocks (segmentReversal k) (segmentBlocks k π))
        (permutedParameter (segmentReversal k) (segParam ψ t)) :=
  (stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T))).restrict
    (fun _ hh => segE_mem hT t hh)

theorem segE_isGK' (t : Fin m → ℂ) :
    segEMap T hT t ∈
    HarishChandraPair.coefficientIntertwiners
      (kFiniteRep (inducedSpace J t) fun k _ _ hv => rightTranslation_mem_inducedSpace hv k)
      (kFiniteLie (inducedSpace J t) (fun _ hv => smooth_of_mem_inducedSpace hv)
        (fun k _ _ hv => rightTranslation_mem_inducedSpace hv k)
        (fun X _ hv => rightDerivative_mem_inducedSpace hv X))
      (kFiniteRep (inducedSpace (B := permutedShape (segmentShape n k) (segmentReversal k))
          (permutedBlocks (segmentReversal k) (segmentBlocks k π))
          (permutedParameter (segmentReversal k) (segParam ψ t)))
        fun k _ _ hv => rightTranslation_mem_inducedSpace hv k)
      (kFiniteLie (inducedSpace (B := permutedShape (segmentShape n k) (segmentReversal k))
          (permutedBlocks (segmentReversal k) (segmentBlocks k π))
          (permutedParameter (segmentReversal k) (segParam ψ t)))
        (fun _ hv => smooth_of_mem_inducedSpace hv)
        (fun k _ _ hv => rightTranslation_mem_inducedSpace hv k)
        (fun X _ hv => rightDerivative_mem_inducedSpace hv X)) := by
  have a1 : ∀ i, ∀ v ∈ (J i).KFinite, ContMDiff (matrixModel F ((segmentBlockShape n k).size i))
      𝓘(ℝ, ℂ) ∞ v := fun i v hv => (J i).smooth v hv.1
  have a2 : ∀ i, ∀ v ∈ (J i).KFinite, ContMDiff (matrixModel F ((segmentBlockShape n k).size i))
      𝓘(ℝ, ℂ) ∞ (segTE T i v) := fun i v hv => smooth_of_mem_inducedSpace (segTE_mem i hv).1
  have a3 : ∀ v ∈ inducedSpace J t, ContMDiff (matrixModel F _) 𝓘(ℝ, ℂ) ∞ v :=
    fun _ hv => smooth_of_mem_inducedSpace hv
  have a4 : ∀ v ∈ inducedSpace J t, ∀ u ∈ (segmentBlockShape n k).unipotentSubgroup F,
      ∀ g, v (u * g) = v g := fun _ hv u hu g => unipotent_of_mem_inducedSpace hv hu g
  have a5 : ∀ v ∈ kFiniteFunctions (inducedSpace J t) (unitaryCompact F _),
      ∀ κ ∈ unitaryCompact F _, slice (segmentBlockShape n k) t v κ ∈
        RealLeviProducts.prodSpan fun i => (J i).KFinite :=
    fun _ hv _ hκ => slice_mem_prodSpan_kFinite hv hκ
  have a6 : ∀ v ∈ inducedSpace (B := permutedShape (segmentShape n k) (segmentReversal k))
      (permutedBlocks (segmentReversal k) (segmentBlocks k π))
      (permutedParameter (segmentReversal k) (segParam ψ t)),
      ContMDiff (matrixModel F _) 𝓘(ℝ, ℂ) ∞ v := fun _ hv => smooth_of_mem_inducedSpace hv
  have a7 : ∀ k' ∈ unitaryCompact F (∑ i, (k i + 1) * (n i + 1)),
      ∀ v ∈ inducedSpace (B := permutedShape (segmentShape n k) (segmentReversal k))
        (permutedBlocks (segmentReversal k) (segmentBlocks k π))
        (permutedParameter (segmentReversal k) (segParam ψ t)),
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) k' v ∈ inducedSpace
        (B := permutedShape (segmentShape n k) (segmentReversal k))
        (permutedBlocks (segmentReversal k) (segmentBlocks k π))
        (permutedParameter (segmentReversal k) (segParam ψ t)) :=
    fun k' _ _ hv => rightTranslation_mem_inducedSpace hv k'
  have hmem : ∀ f ∈ kFiniteFunctions (inducedSpace J t) (unitaryCompact F _),
      stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T)) f ∈
        kFiniteFunctions (inducedSpace (B := permutedShape (segmentShape n k) (segmentReversal k))
          (permutedBlocks (segmentReversal k) (segmentBlocks k π))
          (permutedParameter (segmentReversal k) (segParam ψ t))) (unitaryCompact F _) :=
    fun _ hh => segE_mem hT t hh
  have b1 : ∀ i, ∀ v ∈ (J i).KFinite, ∀ g ∈ unitaryCompact F ((segmentBlockShape n k).size i),
      segTE T i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) g v) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) g (segTE T i v) :=
    fun i v hv g hg => segTE_rightTranslation hT i hv hg
  have b2 : ∀ i, ∀ v ∈ (J i).KFinite, ∀ X, segTE T i (rightDerivative (matrixModel F _) X v) =
      rightDerivative (matrixModel F ((segmentBlockShape n k).size i)) X (segTE T i v) :=
    fun i v hv X => segTE_rightDerivative hT i hv X
  have b3 : ∀ k' ∈ unitaryCompact F (∑ i, (k i + 1) * (n i + 1)), ∀ v ∈ inducedSpace J t,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) k' v ∈ inducedSpace J t :=
    fun k' _ _ hv => rightTranslation_mem_inducedSpace hv k'
  have b4 : ∀ (X : Matrix (Fin (∑ i, (k i + 1) * (n i + 1))) (Fin (∑ i, (k i + 1) * (n i + 1))) F),
      ∀ v ∈ inducedSpace J t, rightDerivative (matrixModel F _) X v ∈ inducedSpace J t :=
    fun X _ hv => rightDerivative_mem_inducedSpace hv X
  have b5 : ∀ (X : Matrix (Fin (∑ i, (k i + 1) * (n i + 1))) (Fin (∑ i, (k i + 1) * (n i + 1))) F),
      ∀ v ∈ inducedSpace (B := permutedShape (segmentShape n k) (segmentReversal k))
        (permutedBlocks (segmentReversal k) (segmentBlocks k π))
        (permutedParameter (segmentReversal k) (segParam ψ t)),
      rightDerivative (matrixModel F _) X v ∈ inducedSpace
        (B := permutedShape (segmentShape n k) (segmentReversal k))
        (permutedBlocks (segmentReversal k) (segmentBlocks k π))
        (permutedParameter (segmentReversal k) (segParam ψ t)) :=
    fun X _ hv => rightDerivative_mem_inducedSpace hv X
  have c1 : ∀ f ∈ kFiniteFunctions (inducedSpace J t) (unitaryCompact F _),
      ∀ k' ∈ unitaryCompact F (∑ i, (k i + 1) * (n i + 1)),
      stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T))
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) k' f) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) k'
          (stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T)) f) :=
    fun f hf _ hk => funext fun g =>
      (stageMap_mul_compact (isSliceEquivariant_tensorMap b1 (a5 f hf)) g hk).symm
  have c2 : ∀ f ∈ kFiniteFunctions (inducedSpace J t) (unitaryCompact F _),
      ∀ X : Matrix (Fin (∑ i, (k i + 1) * (n i + 1))) (Fin (∑ i, (k i + 1) * (n i + 1))) F,
      stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T))
          (rightDerivative (matrixModel F _) X f) =
        rightDerivative (matrixModel F _) X
          (stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T)) f) :=
    fun _ hf X => (stageMap_rightDerivative_of_kFinite a1 a2 b1 b2 a3 b3 b4 a4 a5 hf X).symm
  exact LeviTensor.restrict_mem_coefficientIntertwiners a3 b3 b4 a6 a7 b5 _ hmem c1 c2

theorem segE_isGK (t : Fin m → ℂ) :
    segEMap T hT t ∈
    HarishChandraPair.coefficientIntertwiners (inducedRep J t) (inducedLie J t)
      (inducedRep (B := permutedShape (segmentShape n k) (segmentReversal k))
        (permutedBlocks (segmentReversal k) (segmentBlocks k π))
        (permutedParameter (segmentReversal k) (segParam ψ t)))
      (inducedLie (B := permutedShape (segmentShape n k) (segmentReversal k))
        (permutedBlocks (segmentReversal k) (segmentBlocks k π))
        (permutedParameter (segmentReversal k) (segParam ψ t))) :=
  segE_isGK' hT t

variable (T) in
/-- **The induced embedding** `E(t) : I(J, t) → I(wπ, wλ(t))`, `λ(t) = segParam ψ t`. -/
noncomputable def segE (t : Fin m → ℂ) :
    InducedMap (B := segmentBlockShape n k) J t
      (B' := permutedShape (segmentShape n k) (segmentReversal k))
      (permutedBlocks (segmentReversal k) (segmentBlocks k π))
      (permutedParameter (segmentReversal k) (segParam ψ t)) :=
  ⟨segEMap T hT t, segE_isGK hT t⟩

theorem segE_apply (t : Fin m → ℂ) (h : inducedKFinite J t) :
    (((segE T hT t).1 h : inducedKFinite _ _) : Langlands.GeneralLinear _ F → ℂ) =
      stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T)) h :=
  rfl

include hT in
/-- **Injectivity of `E(t)`**, from the injectivity of the embeddings of the segment images. -/
theorem segE_injective (hinj : ∀ i, Function.Injective (T i)) (t : Fin m → ℂ) :
    Function.Injective (segE T hT t).1 := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  apply Subtype.ext
  have hz : ∀ i, ∀ v ∈ (J i).KFinite, segTE T i v = 0 → v = 0 := by
    intro i v hv h0
    rw [segTE_apply i hv] at h0
    have := hinj i (show T i ⟨v, hv⟩ = T i 0 by
      rw [map_zero]; exact Subtype.ext h0)
    exact congrArg Subtype.val this
  obtain ⟨S, hS⟩ := exists_tensorMap_leftInverse hz
  have hb1 : ∀ i, ∀ v ∈ (J i).KFinite,
      ∀ g ∈ unitaryCompact F ((segmentBlockShape n k).size i),
      segTE T i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) g v) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) g (segTE T i v) :=
    fun i v hv g hg => segTE_rightTranslation hT i hv hg
  have h0 : stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T))
      (h : Langlands.GeneralLinear _ F → ℂ) = 0 :=
    congrArg Subtype.val hh
  exact eq_zero_of_stageMap_eq_zero
    (isSliceEquivariant_tensorMap hb1 fun κ hκ => slice_mem_prodSpan_kFinite h.2 hκ)
    (fun u hu g => unipotent_of_mem_inducedSpace h.2.1 hu g)
    (fun κ hκ hL => by
      rw [← hS _ (slice_mem_prodSpan_kFinite h.2 hκ), hL, map_zero]) h0

variable (T) in
/-- The chart map of `E(t)` on the reversed refinement: it does not depend on `t`. -/
noncomputable def segEChart :
    CompactChart F (segmentBlockShape n k) →ₗ[ℂ]
      CompactChart F ((segmentBlockShape n k).flatten (segRef' n k)) where
  toFun φ κ x := (∏ i, inducingCharacter (segRef' n k i) (permutedParameter Fin.revPerm (ψ i))
      (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i))⁻¹ *
    StageTensor.tensorMap (segTE T) (φ κ) (coarseLevi (segRef' n k) x)
  map_add' φ ψ := by
    funext κ x
    simp only [Pi.add_apply, map_add, mul_add]
  map_smul' a φ := by
    funext κ x
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

variable (T) in
/-- **The chart map of `E(t)`**, on the permuted segment shape. -/
noncomputable def segEChart' :
    CompactChart F (segmentBlockShape n k) →ₗ[ℂ]
      CompactChart F (permutedShape (segmentShape n k) (segmentReversal k)) :=
  (castChart (flatten_segRef' n k)).toLinearMap ∘ₗ segEChart T

include hT in
/-- **`E(t)` is given by one map on the compact charts.** -/
theorem segE_compactRestriction (t : Fin m → ℂ) (h : inducedKFinite J t) :
    compactRestriction ((segE T hT t).1 h) = segEChart' T (compactRestriction h) := by
  have hb1 : ∀ i, ∀ v ∈ (J i).KFinite,
      ∀ g ∈ unitaryCompact F ((segmentBlockShape n k).size i),
      segTE T i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) g v) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) g (segTE T i v) :=
    fun i v hv g hg => segTE_rightTranslation hT i hv hg
  have heq : IsSliceEquivariant (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T)) h :=
    isSliceEquivariant_tensorMap hb1 fun κ hκ => slice_mem_prodSpan_kFinite h.2 hκ
  have hflat : (fun κ : unitaryCompact F _ =>
      slice ((segmentBlockShape n k).flatten (segRef' n k)) (segRevParam (segParam ψ t))
        (stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T)) h) κ) =
      segEChart T (compactRestriction h) := by
    funext κ x
    have h1 := slice_flatten_stageMap (D := segRef' n k) heq (segRevParam (segParam ψ t))
      1 κ.2 x
    simp only [OneMemClass.coe_one, one_mul, map_one, inducingCharacter_one, mul_one,
      one_mul] at h1
    refine h1.trans ?_
    have hχ : (∏ i, inducingCharacter (segRef' n k i)
        (fun j => segRevParam (segParam ψ t)
          ((segmentBlockShape n k).flattenBlockEquiv (segRef' n k) ⟨i, j⟩) - t i)
        (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i)) =
        ∏ i, inducingCharacter (segRef' n k i) (permutedParameter Fin.revPerm (ψ i))
          (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i) :=
      Finset.prod_congr rfl fun i _ =>
        congrArg (fun u => inducingCharacter (segRef' n k i) u
          (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i))
          (segRevParam_segParam (n := n) (k := k) ψ t i)
    exact congrArg (fun a => a⁻¹ * _) hχ
  have hc := castChart_slice (flatten_segRef' n k)
    (s₁ := segRevParam (segParam ψ t))
    (s₂ := permutedParameter (B := segmentShape n k) (segmentReversal k) (segParam ψ t))
    HEq.rfl (stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T)) h)
  rw [hflat] at hc
  exact hc.symm

/-! ### The image of `E(t)` -/

omit hT in
variable (ψ) in
theorem segParam_sub (t : Fin m → ℂ) (i : Fin m) :
    (fun a => segParam ψ t ((segmentBlockShape n k).flattenBlockEquiv (segRef n k) ⟨i, a⟩) -
      t i) = ψ i := by
  funext a
  change segParam ψ t (segmentPosition k ⟨i, a⟩) - t i = _
  rw [segParam_position]
  ring

omit hT in
theorem segTE_injOn (hinj : ∀ i, Function.Injective (T i)) (i : Fin m)
    {a b : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ}
    (ha : a ∈ (J i).KFinite) (hb : b ∈ (J i).KFinite) (h : segTE T i a = segTE T i b) : a = b := by
  rw [segTE_apply i ha, segTE_apply i hb] at h
  exact congrArg Subtype.val (hinj i (Subtype.ext h))

variable (T) in
/-- The inverse of the embedding `T_i` on the image of the value `A_i` of segment `i`. -/
noncomputable def segS (hinj : ∀ i, Function.Injective (T i))
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (hrange : ∀ i, LinearMap.range (T i) = LinearMap.range ((P i).value (ψ i)).1)
    (i : Fin m) :
    inducedKFinite (segInner n k π i) (ψ i) →ₗ[ℂ] (J i).KFinite :=
  (LinearEquiv.ofInjective (T i) (hinj i)).symm.toLinearMap ∘ₗ
    ((P i).value (ψ i)).1.codRestrict (LinearMap.range (T i))
      (fun u => by rw [hrange i]; exact LinearMap.mem_range_self _ u)

omit hT in
theorem segS_spec (hinj : ∀ i, Function.Injective (T i))
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (hrange : ∀ i, LinearMap.range (T i) = LinearMap.range ((P i).value (ψ i)).1)
    (i : Fin m) (u : inducedKFinite (segInner n k π i) (ψ i)) :
    T i (segS T hinj P hrange i u) = ((P i).value (ψ i)).1 u := by
  have h := LinearEquiv.ofInjective_apply (T i) (h := hinj i)
    ((LinearEquiv.ofInjective (T i) (hinj i)).symm
      (((P i).value (ψ i)).1.codRestrict (LinearMap.range (T i))
        (fun u => by rw [hrange i]; exact LinearMap.mem_range_self _ u) u))
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

variable (T) in
/-- The inverses of the embeddings on the images of the segment values, extended to all
functions. -/
noncomputable def segSE (hinj : ∀ i, Function.Injective (T i))
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (hrange : ∀ i, LinearMap.range (T i) = LinearMap.range ((P i).value (ψ i)).1)
    (i : Fin m) :
    (Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ) :=
  kFiniteMapExtend (segS T hinj P hrange i)

section SegS

variable {hinj : ∀ i, Function.Injective (T i)}
  {P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
    (permutedParameter Fin.revPerm)}
  {hrange : ∀ i, LinearMap.range (T i) = LinearMap.range ((P i).value (ψ i)).1}

omit hT in
theorem segSE_mem (i : Fin m) {u : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ}
    (hu : u ∈ inducedKFinite (segInner n k π i) (ψ i)) :
    segSE T hinj P hrange i u ∈ (J i).KFinite :=
  kFiniteMapExtend_mem hu

omit hT in
theorem segTE_segSE (i : Fin m)
    {u : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ}
    (hu : u ∈ inducedKFinite (segInner n k π i) (ψ i)) :
    segTE T i (segSE T hinj P hrange i u) = inducedMapExtend ((P i).value (ψ i)) u := by
  rw [segTE_apply i (segSE_mem i hu), inducedMapExtend_apply _ hu]
  have h1 : (⟨segSE T hinj P hrange i u, segSE_mem i hu⟩ : (J i).KFinite) =
      segS T hinj P hrange i ⟨u, hu⟩ :=
    Subtype.ext (kFiniteMapExtend_apply hu)
  rw [h1, segS_spec]
  rfl

include hT in
theorem segSE_rightTranslation (i : Fin m)
    {u : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ}
    (hu : u ∈ inducedKFinite (segInner n k π i) (ψ i))
    {g : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F}
    (hg : g ∈ unitaryCompact F ((segmentBlockShape n k).size i)) :
    segSE T hinj P hrange i (Whittaker.rightTranslation ℂ _ g u) =
      Whittaker.rightTranslation ℂ _ g (segSE T hinj P hrange i u) := by
  have hu' := kFinite_rightTranslation_mem hu hg
  have hS := segSE_mem (hinj := hinj) (hrange := hrange) i hu
  apply segTE_injOn hinj i (segSE_mem i hu')
    (rightTranslation_mem_kFiniteFunctions (J i).space _ (fun k _ f hf => (J i).translate k f hf)
      hS hg)
  rw [segTE_segSE i hu', segTE_rightTranslation hT i hS hg, segTE_segSE i hu,
    inducedMapExtend_rightTranslation _ hu hg]

include hT in
theorem segSE_rightDerivative (i : Fin m)
    {u : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ}
    (hu : u ∈ inducedKFinite (segInner n k π i) (ψ i))
    (X : Matrix (Fin ((segmentBlockShape n k).size i)) (Fin ((segmentBlockShape n k).size i)) F) :
    segSE T hinj P hrange i (rightDerivative (matrixModel F _) X u) =
      rightDerivative (matrixModel F _) X (segSE T hinj P hrange i u) := by
  have hu' := kFinite_rightDerivative_mem hu X
  have hS := segSE_mem (hinj := hinj) (hrange := hrange) i hu
  apply segTE_injOn hinj i (segSE_mem i hu')
    ⟨(J i).derivative X _ hS.1, rightDerivative_mem_kFiniteVectors (J i).space _ (J i).smooth
      (fun k _ f hf => (J i).translate k f hf) hS X⟩
  rw [segTE_segSE i hu', segTE_rightDerivative hT i hS X, segTE_segSE i hu,
    inducedMapExtend_rightDerivative _ hu X]

end SegS

include hT in
/-- **The image of `E(t)`** is the image of the value at `λ(t)` of the centred family of the
segment presentations. -/
theorem segE_range (hinj : ∀ i, Function.Injective (T i))
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (hreg : ∀ i, (P i).den (ψ i) ≠ 0)
    (hrange : ∀ i, LinearMap.range (T i) = LinearMap.range ((P i).value (ψ i)).1)
    (t : Fin m → ℂ) :
    LinearMap.range (segE T hT t).1 =
      LinearMap.range ((segCentredFamily P hreg).value (segParam ψ t)).1 := by
  have hpar := segParam_sub (n := n) (k := k) ψ t
  have toBase : ∀ i, ∀ {u : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ},
      u ∈ inducedKFinite (segInner n k π i) (fun a => segParam ψ t
        ((segmentBlockShape n k).flattenBlockEquiv (segRef n k) ⟨i, a⟩) - t i) →
      u ∈ inducedKFinite (segInner n k π i) (ψ i) := fun i u hu =>
    (congrArg (fun s => u ∈ inducedKFinite (segInner n k π i) s) (hpar i)).mp hu
  have ofBase : ∀ i, ∀ {u : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ},
      u ∈ inducedKFinite (segInner n k π i) (ψ i) →
      u ∈ inducedKFinite (segInner n k π i) (fun a => segParam ψ t
        ((segmentBlockShape n k).flattenBlockEquiv (segRef n k) ⟨i, a⟩) - t i) := fun i u hu =>
    (congrArg (fun s => u ∈ inducedKFinite (segInner n k π i) s) (hpar i)).mpr hu
  have hVZ : ∀ v ∈ kFiniteFunctions (inducedSpace (segmentBlocks k π) (segParam ψ t))
      (unitaryCompact F _), ∀ κ ∈ unitaryCompact F _,
      slice (segmentBlockShape n k) t v κ ∈
        RealLeviProducts.prodSpan fun i => inducedKFinite (segInner n k π i) (ψ i) := by
    intro v hv κ hκ
    have h1 := slice_mem_prodSpan_of_flatten (D := segRef n k) (π := segInner n k π) t hv hκ
    have e : (fun i => inducedKFinite (segInner n k π i) (fun a => segParam ψ t
        ((segmentBlockShape n k).flattenBlockEquiv (segRef n k) ⟨i, a⟩) - t i)) =
        fun i => inducedKFinite (segInner n k π i) (ψ i) :=
      funext fun i => congrArg (inducedKFinite (segInner n k π i)) (hpar i)
    exact (congrArg (fun Z => slice (segmentBlockShape n k) t v κ ∈
      RealLeviProducts.prodSpan Z) e).mp h1
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    obtain ⟨f, hf, hfeq⟩ := exists_stageMap_lift (J := J) (t := t) (D := segRef n k)
      (π := segInner n k π) (s := segParam ψ t)
      (A := fun i => inducedMapExtend ((P i).value (ψ i))) (T := segTE T)
      (fun i g hg u hu => inducedMapExtend_rightTranslation _ (toBase i hu) hg)
      (fun i g hg v hv => segTE_rightTranslation hT i hv hg)
      (fun i v hv => by
        have hmem : T i ⟨v, hv⟩ ∈ LinearMap.range ((P i).value (ψ i)).1 := by
          rw [← hrange i]
          exact LinearMap.mem_range_self _ _
        obtain ⟨u, hu⟩ := hmem
        refine ⟨u.1, ofBase i u.2, ?_⟩
        rw [inducedMapExtend_apply _ u.2, segTE_apply i hv]
        exact congrArg Subtype.val hu)
      (fun i v hv => (smooth_of_mem_inducedSpace (segTE_mem i hv).1).continuous) h.2
    refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
    exact (segCentredFamily_value_apply P hreg t ⟨f, hf⟩).trans hfeq
  · rintro _ ⟨f, rfl⟩
    have hTK : ∀ i, ∀ v ∈ inducedKFinite (segInner n k π i) (ψ i),
        ∀ g ∈ unitaryCompact F ((segmentBlockShape n k).size i),
        segSE T hinj P hrange i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) g v) =
          Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) g
            (segSE T hinj P hrange i v) :=
      fun i v hv g hg => segSE_rightTranslation hT i hv hg
    have a1 : ∀ i, ∀ v ∈ inducedKFinite (segInner n k π i) (ψ i),
        ContMDiff (matrixModel F ((segmentBlockShape n k).size i)) 𝓘(ℝ, ℂ) ∞ v :=
      fun i v hv => smooth_of_mem_inducedSpace hv.1
    have a2 : ∀ i, ∀ v ∈ inducedKFinite (segInner n k π i) (ψ i),
        segSE T hinj P hrange i v ∈ (J i).space := fun i v hv => (segSE_mem i hv).1
    have a3 : ∀ i, ∀ v ∈ inducedKFinite (segInner n k π i) (ψ i), ∀ X,
        segSE T hinj P hrange i (rightDerivative (matrixModel F _) X v) =
          rightDerivative (matrixModel F ((segmentBlockShape n k).size i)) X
            (segSE T hinj P hrange i v) :=
      fun i v hv X => segSE_rightDerivative hT i hv X
    have a4 : ∀ v ∈ inducedSpace (segmentBlocks k π) (segParam ψ t),
        ContMDiff (matrixModel F _) 𝓘(ℝ, ℂ) ∞ v := fun _ hv => smooth_of_mem_inducedSpace hv
    have a5 : ∀ k' ∈ unitaryCompact F (∑ i, (k i + 1) * (n i + 1)),
        ∀ v ∈ inducedSpace (segmentBlocks k π) (segParam ψ t),
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear _ F) k' v ∈
          inducedSpace (segmentBlocks k π) (segParam ψ t) :=
      fun k' _ _ hv => rightTranslation_mem_inducedSpace hv k'
    have a6 : ∀ (X : Matrix (Fin (∑ i, (k i + 1) * (n i + 1)))
        (Fin (∑ i, (k i + 1) * (n i + 1))) F),
        ∀ v ∈ inducedSpace (segmentBlocks k π) (segParam ψ t),
        rightDerivative (matrixModel F _) X v ∈
          inducedSpace (segmentBlocks k π) (segParam ψ t) :=
      fun X _ hv => rightDerivative_mem_inducedSpace hv X
    have a7 : ∀ v ∈ inducedSpace (segmentBlocks k π) (segParam ψ t),
        ∀ u ∈ (segmentBlockShape n k).unipotentSubgroup F, ∀ g, v (u * g) = v g :=
      fun _ hv u hu g => unipotent_of_mem_inducedSpace hv
        (unipotentSubgroup_le_flatten (segRef n k) hu) g
    have hh : stageMap (segmentBlockShape n k) t
        (StageTensor.tensorMap (segSE T hinj P hrange)) f ∈ inducedKFinite J t :=
      stageMap_mem_inducedKFinite_coarse (C := segmentBlockShape n k) (z := t) (J := J)
        (Z := fun i => inducedKFinite (segInner n k π i) (ψ i))
        (T := segSE T hinj P hrange)
        (V := inducedSpace (segmentBlocks k π) (segParam ψ t))
        a1 a2 hTK a3 a4 a5 a6 a7 hVZ f.2
    refine ⟨⟨_, hh⟩, Subtype.ext ?_⟩
    change stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segTE T))
      (stageMap (segmentBlockShape n k) t (StageTensor.tensorMap (segSE T hinj P hrange)) f) = _
    rw [stageMap_comp (isSliceEquivariant_tensorMap hTK fun κ hκ => hVZ f f.2 κ hκ),
      segCentredFamily_value_apply P hreg t f]
    refine stageMap_congr fun κ hκ => ?_
    rw [LinearMap.comp_apply, StageTensor.tensorMap_comp _ _ (hVZ f f.2 κ hκ)]
    exact StageTensor.tensorMap_congr (fun i v hv => segTE_segSE i hv) (hVZ f f.2 κ hκ)

end Embedding

end Langlands.NormalizedIntertwining.Archimedean.Stages
