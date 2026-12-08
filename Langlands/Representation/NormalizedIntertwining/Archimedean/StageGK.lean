import Langlands.Representation.NormalizedIntertwining.Archimedean.StageExact
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv

/-!
# Induced maps as maps of `(𝔤, K)`-modules

Maps of `(𝔤, K)`-modules between block inductions act on functions, commuting with right
translation by `K` and with right derivatives; conversely the induced maps of
`StageInduction.lean` restrict to maps of `(𝔤, K)`-modules. See the paired Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Geometric (BlockRefinement)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ}

/-! ### Maps of `(𝔤, K)`-modules on functions -/

section InducedMap

variable {B B' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'} {s : Fin B.length → ℂ}
  {s' : Fin B'.length → ℂ}

theorem kFinite_rightTranslation_mem {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite π s) {k : Langlands.GeneralLinear N F}
    (hk : k ∈ unitaryCompact F N) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f ∈ inducedKFinite π s :=
  rightTranslation_mem_kFiniteFunctions _ _ (fun k _ _ hv => rightTranslation_mem_inducedSpace hv k)
    hf hk

theorem kFinite_rightDerivative_mem {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite π s) (X : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) X f ∈ inducedKFinite π s :=
  ⟨rightDerivative_mem_inducedSpace hf.1 X, rightDerivative_mem_kFiniteVectors (inducedSpace π s) _
    (fun _ hv => hv.1) (fun k _ _ hv => rightTranslation_mem_inducedSpace hv k) hf X⟩

/-- A map of `(𝔤, K)`-modules commutes with right translation by `K`. -/
theorem inducedMap_rightTranslation (A : InducedMap π s π' s') (f : inducedKFinite π s)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    ((A.1 ⟨_, kFinite_rightTranslation_mem f.2 hk⟩ : inducedKFinite π' s') :
        Langlands.GeneralLinear N F → ℂ) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k (A.1 f) := by
  let k' : Matrix.unitaryGroup (Fin N) F := ⟨(k : Matrix (Fin N) (Fin N) F), hk⟩
  have hk' : (Unitary.toUnits k' : Langlands.GeneralLinear N F) = k := Units.ext rfl
  have h := (HarishChandraPair.mem_coefficientIntertwiners.mp A.2).1 k' f
  have h1 : (inducedRep π s k' f : inducedKFinite π s) = ⟨_, kFinite_rightTranslation_mem f.2 hk⟩ :=
    Subtype.ext (by rw [inducedRep, kFiniteRep_apply_coe, hk'])
  rw [h1] at h
  rw [h]
  change (kFiniteRep _ _ k' (A.1 f) : Langlands.GeneralLinear N F → ℂ) = _
  rw [kFiniteRep_apply_coe, hk']

/-- A map of `(𝔤, K)`-modules commutes with right derivatives. -/
theorem inducedMap_rightDerivative (A : InducedMap π s π' s') (f : inducedKFinite π s)
    (X : Matrix (Fin N) (Fin N) F) :
    ((A.1 ⟨_, kFinite_rightDerivative_mem f.2 X⟩ : inducedKFinite π' s') :
        Langlands.GeneralLinear N F → ℂ) =
      rightDerivative (matrixModel F N) X (A.1 f) := by
  have h := (HarishChandraPair.mem_coefficientIntertwiners.mp A.2).2 (1 ⊗ₜ X) f
  have h1 : (inducedLie π s (1 ⊗ₜ X) f : inducedKFinite π s) =
      ⟨_, kFinite_rightDerivative_mem f.2 X⟩ :=
    Subtype.ext (kFiniteLie_one_tmul_apply_coe _ _ _ _ X f)
  rw [h1] at h
  rw [h]
  exact kFiniteLie_one_tmul_apply_coe _ _ _ _ X (A.1 f)

/-- A map of `(𝔤, K)`-modules extended linearly to all functions. -/
noncomputable def inducedMapExtend (A : InducedMap π s π' s') :
    (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear N F → ℂ) :=
  LeviTensor.extendLinear (inducedKFinite π s) ((inducedKFinite π' s').subtype ∘ₗ A.1)

theorem inducedMapExtend_apply (A : InducedMap π s π' s') {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite π s) : inducedMapExtend A f = A.1 ⟨f, hf⟩ :=
  LeviTensor.extendLinear_apply_of_mem _ _ hf

theorem inducedMapExtend_mem (A : InducedMap π s π' s') {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite π s) : inducedMapExtend A f ∈ inducedKFinite π' s' := by
  rw [inducedMapExtend_apply A hf]
  exact (A.1 ⟨f, hf⟩).2

theorem inducedMapExtend_rightTranslation (A : InducedMap π s π' s')
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedKFinite π s)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    inducedMapExtend A (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k (inducedMapExtend A f) := by
  rw [inducedMapExtend_apply A (kFinite_rightTranslation_mem hf hk), inducedMapExtend_apply A hf]
  exact inducedMap_rightTranslation A ⟨f, hf⟩ hk

theorem inducedMapExtend_rightDerivative (A : InducedMap π s π' s')
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedKFinite π s)
    (X : Matrix (Fin N) (Fin N) F) :
    inducedMapExtend A (rightDerivative (matrixModel F N) X f) =
      rightDerivative (matrixModel F N) X (inducedMapExtend A f) := by
  rw [inducedMapExtend_apply A (kFinite_rightDerivative_mem hf X), inducedMapExtend_apply A hf]
  exact inducedMap_rightDerivative A ⟨f, hf⟩ X

end InducedMap

/-! ### Induced maps of `(𝔤, K)`-modules -/

section StageGK

variable {C : BlockShape N}

open StageTensor in
/-- For `K`-finite functions of `V` as in `stageMap_mem_inducedKFinite`, the induced map commutes
with right derivatives. -/
theorem stageMap_rightDerivative_of_kFinite {z : Fin C.length → ℂ}
    {Z : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ)}
    {T : ∀ i, (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hTZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ (T i v))
    (hTK : ∀ i, ∀ v ∈ Z i, ∀ k ∈ unitaryCompact F (C.size i),
      T i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k v) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k (T i v))
    (hTR : ∀ i, ∀ v ∈ Z i, ∀ X, T i (rightDerivative (matrixModel F (C.size i)) X v) =
      rightDerivative (matrixModel F (C.size i)) X (T i v))
    {V : Submodule ℂ (Langlands.GeneralLinear N F → ℂ)}
    (hVs : ∀ v ∈ V, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ v)
    (hVK : ∀ k ∈ unitaryCompact F N, ∀ v ∈ V,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k v ∈ V)
    (hVX : ∀ (X : Matrix (Fin N) (Fin N) F), ∀ v ∈ V, rightDerivative (matrixModel F N) X v ∈ V)
    (hVU : ∀ v ∈ V, ∀ u ∈ C.unipotentSubgroup F, ∀ g, v (u * g) = v g)
    (hVZ : ∀ v ∈ kFiniteFunctions V (unitaryCompact F N), ∀ κ ∈ unitaryCompact F N,
      slice C z v κ ∈ RealLeviProducts.prodSpan Z)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ kFiniteFunctions V (unitaryCompact F N))
    (X : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) X (stageMap C z (tensorMap T) f) =
      stageMap C z (tensorMap T) (rightDerivative (matrixModel F N) X f) := by
  have hX : rightDerivative (matrixModel F N) X f ∈ kFiniteFunctions V (unitaryCompact F N) :=
    ⟨hVX X f hf.1, rightDerivative_mem_kFiniteVectors V _ hVs hVK hf X⟩
  have hfin := (mem_kFiniteVectors_iff _ _ _).mp hf.2
  let W := (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (k : Langlands.GeneralLinear N F) f)).map (sliceMap C z 1)
  have hWZ : W ≤ RealLeviProducts.prodSpan Z := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hVZ _ (rightTranslation_mem_kFiniteFunctions V _ hVK hf k.2) 1 (one_mem _)
  have hWs : ∀ κ ∈ unitaryCompact F N, slice C z f κ ∈ W := by
    intro κ hκ
    refine ⟨_, Submodule.subset_span ⟨⟨κ, hκ⟩, rfl⟩, ?_⟩
    change slice C z (fun x => f (x * κ)) 1 = slice C z f κ
    rw [← slice_mul_right, one_mul]
  exact rightDerivative_stageMap_tensorMap hZ hTZ hTR (hVs f hf.1) (hVU f hf.1)
    (isSliceEquivariant_tensorMap hTK (hVZ f hf)) X (isSliceEquivariant_tensorMap hTK (hVZ _ hX))
    W hWZ hWs

open StageTensor in
/-- **Induced maps of `(𝔤, K)`-modules.** Under the hypotheses of
`stageMap_rightDerivative_of_kFinite`, if the induced map sends the `K`-finite functions of `V₁`
into those of a space `V₂` stable under `K` and right derivatives, its restriction is a map of
`(𝔤, K)`-modules. -/
theorem stageMap_mem_coefficientIntertwiners {z : Fin C.length → ℂ}
    {Z : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ)}
    {T : ∀ i, (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hTZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ (T i v))
    (hTK : ∀ i, ∀ v ∈ Z i, ∀ k ∈ unitaryCompact F (C.size i),
      T i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k v) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k (T i v))
    (hTR : ∀ i, ∀ v ∈ Z i, ∀ X, T i (rightDerivative (matrixModel F (C.size i)) X v) =
      rightDerivative (matrixModel F (C.size i)) X (T i v))
    {V₁ V₂ : Submodule ℂ (Langlands.GeneralLinear N F → ℂ)}
    (hV₁s : ∀ v ∈ V₁, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ v)
    (hV₁K : ∀ k ∈ unitaryCompact F N, ∀ v ∈ V₁,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k v ∈ V₁)
    (hV₁X : ∀ (X : Matrix (Fin N) (Fin N) F), ∀ v ∈ V₁, rightDerivative (matrixModel F N) X v ∈ V₁)
    (hV₁U : ∀ v ∈ V₁, ∀ u ∈ C.unipotentSubgroup F, ∀ g, v (u * g) = v g)
    (hV₁Z : ∀ v ∈ kFiniteFunctions V₁ (unitaryCompact F N), ∀ κ ∈ unitaryCompact F N,
      slice C z v κ ∈ RealLeviProducts.prodSpan Z)
    (hV₂s : ∀ v ∈ V₂, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ v)
    (hV₂K : ∀ k ∈ unitaryCompact F N, ∀ v ∈ V₂,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k v ∈ V₂)
    (hV₂X : ∀ (X : Matrix (Fin N) (Fin N) F), ∀ v ∈ V₂, rightDerivative (matrixModel F N) X v ∈ V₂)
    (hmem : ∀ f ∈ kFiniteFunctions V₁ (unitaryCompact F N),
      stageMap C z (tensorMap T) f ∈ kFiniteFunctions V₂ (unitaryCompact F N)) :
    (stageMap C z (tensorMap T)).restrict hmem ∈ HarishChandraPair.coefficientIntertwiners
      (kFiniteRep V₁ hV₁K) (kFiniteLie V₁ hV₁s hV₁K hV₁X)
      (kFiniteRep V₂ hV₂K) (kFiniteLie V₂ hV₂s hV₂K hV₂X) :=
  LeviTensor.restrict_mem_coefficientIntertwiners hV₁s hV₁K hV₁X hV₂s hV₂K hV₂X _ hmem
    (fun f hf _ hk => funext fun g =>
      (stageMap_mul_compact (isSliceEquivariant_tensorMap hTK (hV₁Z f hf)) g hk).symm)
    (fun _ hf X => (stageMap_rightDerivative_of_kFinite hZ hTZ hTK hTR hV₁s hV₁K hV₁X hV₁U hV₁Z
      hf X).symm)

end StageGK

end Langlands.NormalizedIntertwining.Archimedean.Stages
