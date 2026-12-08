import Langlands.Representation.NormalizedIntertwining.Archimedean.StageRestriction

/-!
# Algebra of induced maps

Compositions, injectivity and images of the induced maps `stageMap C z (⊗_i T_i)` of
`StageInduction.lean`, and their membership in block inductions of the coarse shape `C`. See
the paired Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Geometric (BlockRefinement)

variable {F : Type} [RCLike F] {N : ℕ} {C : BlockShape N}

/-! ### Slices and compositions -/

/-- The slice at a unitary point of the induced map is the image of the slice. -/
theorem slice_stageMap_of_compact {z : Fin C.length → ℂ}
    {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : IsSliceEquivariant C z L f) {κ : Langlands.GeneralLinear N F}
    (hκ : κ ∈ unitaryCompact F N) :
    slice C z (stageMap C z L f) κ = L (slice C z f κ) := by
  funext m
  have h := stageMap_apply hf (C.leviInParabolic F m) hκ
  rw [C.leviInParabolic_val, BlockShape.leviProjection_section] at h
  simp only [slice]
  rw [h, ← mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero z m), one_mul]

/-- Composition of induced maps. -/
theorem stageMap_comp {z : Fin C.length → ℂ}
    {L L' : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : IsSliceEquivariant C z L f) :
    stageMap C z L' (stageMap C z L f) = stageMap C z (L' ∘ₗ L) f := by
  funext g
  change inducingCharacter C z (C.leviProjection F (iwasawaParabolic C g)) *
      L' (slice C z (stageMap C z L f) (iwasawaCompact C g))
        (C.leviProjection F (iwasawaParabolic C g)) =
    inducingCharacter C z (C.leviProjection F (iwasawaParabolic C g)) *
      L' (L (slice C z f (iwasawaCompact C g))) (C.leviProjection F (iwasawaParabolic C g))
  rw [slice_stageMap_of_compact hf (iwasawaCompact C g).2]

/-- The induced map is invariant under left translation by the unipotent radical of `C`. -/
theorem stageMap_unipotent_coarse {z : Fin C.length → ℂ}
    {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : IsSliceEquivariant C z L f) {u : Langlands.GeneralLinear N F}
    (hu : u ∈ C.unipotentSubgroup F) (g : Langlands.GeneralLinear N F) :
    stageMap C z L f (u * g) = stageMap C z L f g := by
  obtain ⟨p, hp, rfl⟩ := hu
  have hp' : C.leviProjection F p = 1 := hp
  have h : ((C.parabolic F).subtype p : Langlands.GeneralLinear N F) * g =
      ((p * iwasawaParabolic C g : C.parabolic F) : Langlands.GeneralLinear N F) *
        (iwasawaCompact C g : Langlands.GeneralLinear N F) := by
    conv_lhs => rw [iwasawa_eq C g]
    rw [Subgroup.coe_mul, mul_assoc]
    rfl
  rw [h, stageMap_apply hf _ (iwasawaCompact C g).2, map_mul, hp', one_mul]
  rfl

/-- The slice at any point of the induced map: a right translate of the image of the slice at
the unitary factor. -/
theorem slice_stageMap {z : Fin C.length → ℂ}
    {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : IsSliceEquivariant C z L f) (q : C.parabolic F) {κ : Langlands.GeneralLinear N F}
    (hκ : κ ∈ unitaryCompact F N) :
    slice C z (stageMap C z L f) ((q : Langlands.GeneralLinear N F) * κ) =
      inducingCharacter C z (C.leviProjection F q) •
        fun m => L (slice C z f κ) (m * C.leviProjection F q) := by
  funext m
  have h := stageMap_apply hf (C.leviInParabolic F m * q) hκ
  rw [Subgroup.coe_mul, C.leviInParabolic_val, map_mul, BlockShape.leviProjection_section,
    mul_assoc] at h
  simp only [slice, Pi.smul_apply, smul_eq_mul]
  rw [h, inducingCharacter_mul, mul_assoc, ← mul_assoc _ (inducingCharacter C z m),
    inv_mul_cancel₀ (inducingCharacter_ne_zero z m), one_mul]

/-! ### Injectivity -/

open StageTensor in
/-- Maps that are injective on the `Z_j` have a tensor product that is injective on the span of
products of the `Z_j`: it has a left inverse there. -/
theorem exists_tensorMap_leftInverse {c : ℕ} {α : Fin c → Type}
    {Z : ∀ j, Submodule ℂ (α j → ℂ)} {T : ∀ j, (α j → ℂ) →ₗ[ℂ] (α j → ℂ)}
    (hT : ∀ j, ∀ v ∈ Z j, T j v = 0 → v = 0) :
    ∃ S : ∀ j, (α j → ℂ) →ₗ[ℂ] (α j → ℂ), ∀ φ ∈ RealLeviProducts.prodSpan Z,
      tensorMap S (tensorMap T φ) = φ := by
  have hinj : ∀ j, LinearMap.ker (T j ∘ₗ (Z j).subtype) = ⊥ := fun j =>
    LinearMap.ker_eq_bot'.mpr fun v hv => Subtype.ext (hT j v.1 v.2 hv)
  choose g hg using fun j => LinearMap.exists_leftInverse_of_injective _ (hinj j)
  refine ⟨fun j => (Z j).subtype ∘ₗ g j, fun φ hφ => ?_⟩
  rw [tensorMap_comp _ _ hφ]
  have hid : ∀ j, ∀ v ∈ Z j, (((Z j).subtype ∘ₗ g j) ∘ₗ T j) v =
      (LinearMap.id : (α j → ℂ) →ₗ[ℂ] (α j → ℂ)) v := fun j v hv =>
    congrArg Subtype.val (LinearMap.congr_fun (hg j) ⟨v, hv⟩)
  rw [tensorMap_congr hid hφ]
  induction hφ using prodSpan_induction with
  | hprod v hv => rw [tensorMap_prod]; rfl
  | hzero => simp
  | hadd φ ψ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  | hsmul a φ _ h₁ => rw [map_smul, h₁]

/-- **Injectivity of the induced map.** A function left invariant under the unipotent radical of
`C` whose induced map vanishes is zero, when `L` is injective on its slices at unitary
points. -/
theorem eq_zero_of_stageMap_eq_zero {z : Fin C.length → ℂ}
    {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : IsSliceEquivariant C z L f) (hU : ∀ u ∈ C.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    (hL : ∀ κ ∈ unitaryCompact F N, L (slice C z f κ) = 0 → slice C z f κ = 0)
    (h0 : stageMap C z L f = 0) : f = 0 := by
  funext g
  have hκ := (iwasawaCompact C g).2
  have hs : slice C z f (iwasawaCompact C g) = 0 := by
    refine hL _ hκ ?_
    rw [← slice_stageMap_of_compact hf hκ, h0]
    funext m
    simp [slice]
  rw [iwasawa_eq C g, apply_parabolic_mul_of_unipotent C z hU, hs]
  simp

/-! ### Membership for coarse sources and coarse targets -/

open StageTensor in
/-- **Induced maps out of a block induction of the coarse shape.** For blocks `J` of `C`, maps
`T_i` sending the `K`-finite functions of `J_i` into `I_{D_i}(ρ_i, s|_i - t_i)`, compatibly with
unitary right translations and right derivatives, give an induced map from `I(J, t)` to
`I_{C.flatten D}(ρ, s)` on `K`-finite functions. -/
theorem stageMap_coarse_mem_inducedKFinite {J : Blocks F C} {t : Fin C.length → ℂ}
    {D : BlockRefinement C} {ρ : ∀ i, Blocks F (D i)} {s : Fin (C.flatten D).length → ℂ}
    {T : ∀ i, (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hT : ∀ i, ∀ v ∈ (J i).KFinite,
      T i v ∈ inducedSpace (ρ i) fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - t i)
    (hTK : ∀ i, ∀ v ∈ (J i).KFinite, ∀ k ∈ unitaryCompact F (C.size i),
      T i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k v) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k (T i v))
    (hTR : ∀ i, ∀ v ∈ (J i).KFinite, ∀ X, T i (rightDerivative (matrixModel F (C.size i)) X v) =
      rightDerivative (matrixModel F (C.size i)) X (T i v))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedKFinite J t) :
    stageMap C t (tensorMap T) f ∈ inducedKFinite (flattenBlocks D ρ) s :=
  stageMap_mem_inducedKFinite (V := inducedSpace J t) (Z := fun i => (J i).KFinite)
    (fun i v hv => (J i).smooth v hv.1) hT hTK hTR (fun _ hv => hv.1)
    (fun k _ _ hv => rightTranslation_mem_inducedSpace hv k)
    (fun X _ hv => rightDerivative_mem_inducedSpace hv X)
    (fun _ hv u hu g => (hv.2 []).1 u hu g)
    (fun v hv κ hκ => by
      have h := slice_mem_kFiniteLeviProduct (⟨v, hv⟩ : inducedKFinite J t) ⟨κ, hκ⟩
      rw [kFiniteLeviProduct_eq_productSpan] at h
      exact h) hf

open StageTensor in
/-- **Induced maps into a block induction of the coarse shape.** Let `V` be as in
`stageMap_mem_inducedKFinite`, and let `T_i` send `Z_i` into the space of the block `J_i`,
compatibly with unitary right translations and right derivatives. Then
`stageMap C z (⊗_i T_i)` sends the `K`-finite functions of `V` into `I(J, z)`. -/
theorem stageMap_mem_inducedKFinite_coarse {z : Fin C.length → ℂ} {J : Blocks F C}
    {Z : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ)}
    {T : ∀ i, (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hT : ∀ i, ∀ v ∈ Z i, T i v ∈ (J i).space)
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
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ kFiniteFunctions V (unitaryCompact F N)) :
    stageMap C z (tensorMap T) f ∈ inducedKFinite J z := by
  have hTZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ (T i v) :=
    fun i v hv => (J i).smooth _ (hT i v hv)
  have hder : ∀ f' ∈ kFiniteFunctions V (unitaryCompact F N), ∀ X,
      rightDerivative (matrixModel F N) X f' ∈ kFiniteFunctions V (unitaryCompact F N) :=
    fun f' hf' X => ⟨hVX X f' hf'.1, rightDerivative_mem_kFiniteVectors V _ hVs hVK hf' X⟩
  have hit : ∀ Xs, iteratedRightDerivative F Xs f ∈ kFiniteFunctions V (unitaryCompact F N) := by
    intro Xs
    induction Xs with
    | nil => exact hf
    | cons X Xs ih => exact hder _ ih X
  have heq : ∀ f' ∈ kFiniteFunctions V (unitaryCompact F N),
      IsSliceEquivariant C z (tensorMap T) f' :=
    fun f' hf' => isSliceEquivariant_tensorMap hTK (hVZ f' hf')
  have hW : ∀ f' ∈ kFiniteFunctions V (unitaryCompact F N),
      ∃ W : Submodule ℂ (C.Levi F → ℂ), FiniteDimensional ℂ W ∧
        W ≤ RealLeviProducts.prodSpan Z ∧ ∀ κ ∈ unitaryCompact F N, slice C z f' κ ∈ W := by
    intro f' hf'
    have := (mem_kFiniteVectors_iff _ _ _).mp hf'.2
    refine ⟨(Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (k : Langlands.GeneralLinear N F) f')).map (sliceMap C z 1),
      inferInstance, ?_, fun κ hκ => ?_⟩
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hVZ _ (rightTranslation_mem_kFiniteFunctions V _ hVK hf' k.2) 1 (one_mem _)
    · refine ⟨_, Submodule.subset_span ⟨⟨κ, hκ⟩, rfl⟩, ?_⟩
      change slice C z (fun x => f' (x * κ)) 1 = slice C z f' κ
      rw [← slice_mul_right, one_mul]
  have hcomm : ∀ Xs, iteratedRightDerivative F Xs (stageMap C z (tensorMap T) f) =
      stageMap C z (tensorMap T) (iteratedRightDerivative F Xs f) := by
    intro Xs
    induction Xs with
    | nil => rfl
    | cons X Xs ih =>
      show rightDerivative (matrixModel F N) X
          (iteratedRightDerivative F Xs (stageMap C z (tensorMap T) f)) =
        stageMap C z (tensorMap T)
          (rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs f))
      rw [ih]
      obtain ⟨W, hWf, hWZ, hWs⟩ := hW _ (hit Xs)
      exact rightDerivative_stageMap_tensorMap hZ hTZ hTR (hVs _ (hit Xs).1)
        (hVU _ (hit Xs).1) (heq _ (hit Xs)) X (heq _ (hder _ (hit Xs) X)) W hWZ hWs
  have hcov : ∀ f' ∈ kFiniteFunctions V (unitaryCompact F N),
      stageMap C z (tensorMap T) f' ∈ covariantFunctions J z := by
    intro f' hf'
    refine ⟨fun u hu g => stageMap_unipotent_coarse (heq f' hf') hu g, fun g => ?_⟩
    have hκ := (iwasawaCompact C g).2
    have hY : tensorMap T (slice C z f' (iwasawaCompact C g)) ∈
        RealLeviProducts.prodSpan fun i => (J i).space :=
      tensorMap_mem_prodSpan hT (hVZ f' hf' _ hκ)
    have hY' := comp_mem_prodSpan (fun j (x : Langlands.GeneralLinear (C.size j) F) =>
      x * C.leviProjection F (iwasawaParabolic C g) j)
      (fun j v hv => (J j).translate (C.leviProjection F (iwasawaParabolic C g) j) v hv) hY
    rw [iwasawa_eq C g, slice_stageMap (heq f' hf') _ hκ, leviProduct_eq_productSpan]
    exact Submodule.smul_mem _ _ hY'
  refine ⟨⟨?_, fun Xs => ?_⟩, ?_⟩
  · obtain ⟨W, hWf, hWZ, hWs⟩ := hW f hf
    exact contMDiff_stageMap (heq f hf) (hVs f hf.1) W hWs fun w hw =>
      (isLeviSmooth_inducingCharacter (F := F) C z).mul (isLeviSmooth_tensorMap hTZ (hWZ hw))
  · rw [hcomm Xs]
    exact hcov _ (hit Xs)
  · exact stageMap_mem_kFiniteVectors (heq f hf) hf.2

end Langlands.NormalizedIntertwining.Archimedean.Stages
