import Langlands.Representation.NormalizedIntertwining.Archimedean.StageDerivative

/-!
# The induced map lands in the induced space of a refinement

For a block shape `C`, a refinement `D` of `C`, blocks `ρ i` of the refinements `D i` and
linear maps `T_i` sending a space `Z_i` of smooth functions on `GL_{C_i}(F)` into the block
inductions `I_{D_i}(ρ_i, s|_i - z_i)`, compatibly with unitary translations and right
derivatives, the induced map `stageMap C z (⊗_i T_i)` sends every `K`-finite function of a
suitable space `V` into the `K`-finite functions of `I_{C.flatten D}(ρ, s)`. See the paired
Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Geometric (BlockRefinement)

variable {F : Type} [RCLike F] {N : ℕ} {C : BlockShape N}

/-! ### Products of elements of spans -/

/-- If the products `x ↦ ∏_i g_i(p_i x)` of generators `g_i ∈ G_i` lie in a submodule `S`, so do
the products of elements of the spans of the `G_i`. -/
theorem prod_mem_of_mem_span {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    {Y : ι → Type*} (p : ∀ i, X → Y i) (G : ∀ i, Set (Y i → ℂ)) (S : Submodule ℂ (X → ℂ))
    (hG : ∀ g : ∀ i, Y i → ℂ, (∀ i, g i ∈ G i) → (fun x => ∏ i, g i (p i x)) ∈ S)
    (Φ : ∀ i, Y i → ℂ) (hΦ : ∀ i, Φ i ∈ Submodule.span ℂ (G i)) :
    (fun x => ∏ i, Φ i (p i x)) ∈ S := by
  suffices h : ∀ s : Finset ι, ∀ Φ : ∀ i, Y i → ℂ,
      (∀ i ∈ s, Φ i ∈ Submodule.span ℂ (G i)) → (∀ i ∉ s, Φ i ∈ G i) →
        (fun x => ∏ i, Φ i (p i x)) ∈ S from
    h Finset.univ Φ (fun i _ => hΦ i) (fun i hi => absurd (Finset.mem_univ i) hi)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun Φ _ h => hG Φ fun i => h i (Finset.notMem_empty i)
  | insert a s ha ih =>
    intro Φ h₁ h₂
    have hrest : ∀ (φ : Y a → ℂ) (x : X), ∏ i, Function.update Φ a φ i (p i x) =
        φ (p a x) * ∏ i ∈ {a}ᶜ, Φ i (p i x) := by
      intro φ x
      rw [Fintype.prod_eq_mul_prod_compl a, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hia : i ≠ a := by simpa using hi
      rw [Function.update_of_ne hia]
    have key : ∀ φ ∈ Submodule.span ℂ (G a),
        (fun x => ∏ i, Function.update Φ a φ i (p i x)) ∈ S := by
      intro φ hφ
      induction hφ using Submodule.span_induction with
      | mem φ hφ =>
        refine ih _ (fun i hi => ?_) (fun i hi => ?_)
        · have hia : i ≠ a := fun h => ha (h ▸ hi)
          rw [Function.update_of_ne hia]
          exact h₁ i (Finset.mem_insert_of_mem hi)
        · by_cases hia : i = a
          · subst hia
            rw [Function.update_self]
            exact hφ
          · rw [Function.update_of_ne hia]
            exact h₂ i fun h => (Finset.mem_insert.mp h).elim hia hi
      | zero =>
        have h0 : (fun x => ∏ i, Function.update Φ a (0 : Y a → ℂ) i (p i x)) = 0 := by
          funext x
          rw [hrest]
          simp
        rw [h0]
        exact S.zero_mem
      | add φ ψ _ _ hφ hψ =>
        have hs : (fun x => ∏ i, Function.update Φ a (φ + ψ) i (p i x)) =
            (fun x => ∏ i, Function.update Φ a φ i (p i x)) +
              fun x => ∏ i, Function.update Φ a ψ i (p i x) := by
          funext x
          simp only [Pi.add_apply, hrest]
          ring
        rw [hs]
        exact S.add_mem hφ hψ
      | smul c φ _ hφ =>
        have hs : (fun x => ∏ i, Function.update Φ a (c • φ) i (p i x)) =
            c • fun x => ∏ i, Function.update Φ a φ i (p i x) := by
          funext x
          simp only [Pi.smul_apply, smul_eq_mul, hrest]
          ring
        rw [hs]
        exact S.smul_mem c hφ
    have h := key (Φ a) (h₁ a (Finset.mem_insert_self a s))
    rwa [Function.update_eq_self] at h

open StageTensor in
/-- An element of a span of product functions is invariant under maps `τ_j` of the factors
that leave every element of the factor spaces invariant. -/
theorem prodSpan_apply_map {c : ℕ} {α : Fin c → Type} {W : ∀ j, Submodule ℂ (α j → ℂ)}
    (τ : ∀ j, α j → α j) (hτ : ∀ j, ∀ v ∈ W j, ∀ x, v (τ j x) = v x)
    {φ : (∀ j, α j) → ℂ} (hφ : φ ∈ RealLeviProducts.prodSpan W) (κ : ∀ j, α j) :
    φ (fun j => τ j (κ j)) = φ κ := by
  induction hφ using prodSpan_induction with
  | hprod v hv => exact Finset.prod_congr rfl fun j _ => hτ j (v j) (hv j) (κ j)
  | hzero => rfl
  | hadd φ ψ _ _ h₁ h₂ => simp only [Pi.add_apply, h₁, h₂]
  | hsmul a φ _ h₁ => simp only [Pi.smul_apply, h₁]

/-! ### Blocks of a flattened shape -/

section Flatten

variable (D : BlockRefinement C)

/-- The blocks of the flattened shape `C.flatten D` given by blocks `ρ i` of the refinements
`D i`: the block numbered by `(i, j)` is `ρ i j`. -/
def flattenBlocks (ρ : ∀ i, Blocks F (D i)) : Blocks F (C.flatten D) :=
  fun q => ρ ((C.flattenBlockEquiv D).symm q).1 ((C.flattenBlockEquiv D).symm q).2

variable {D}

/-- Products over the coarse blocks of elements of the tensor products `ρ_i` lie in the tensor
product of the flattened blocks. -/
theorem prod_mem_leviProduct_flatten {ρ : ∀ i, Blocks F (D i)}
    {φ : ∀ i, (D i).Levi F → ℂ} (hφ : ∀ i, φ i ∈ leviProduct (ρ i)) :
    (fun x : (C.flatten D).Levi F =>
      ∏ i, φ i (Geometric.flattenedLeviProductEquiv F C D x i)) ∈
        leviProduct (flattenBlocks D ρ) := by
  refine prod_mem_of_mem_span (fun i x => Geometric.flattenedLeviProductEquiv F C D x i)
    (fun i => {φ | ∃ v : ∀ j, (ρ i j).space,
      φ = fun m => ∏ j, (v j : Langlands.GeneralLinear ((D i).size j) F → ℂ) (m j)})
    _ (fun g hg => ?_) φ hφ
  choose v hv using hg
  have e : (fun x : (C.flatten D).Levi F =>
      ∏ i, g i (Geometric.flattenedLeviProductEquiv F C D x i)) =
      fun x => ∏ q, (v ((C.flattenBlockEquiv D).symm q).1 ((C.flattenBlockEquiv D).symm q).2 :
          Langlands.GeneralLinear ((D ((C.flattenBlockEquiv D).symm q).1).size
            ((C.flattenBlockEquiv D).symm q).2) F → ℂ) (x q) := by
    funext x
    simp only [hv]
    calc ∏ i, ∏ j, (v i j : Langlands.GeneralLinear ((D i).size j) F → ℂ)
          (Geometric.flattenedLeviProductEquiv F C D x i j)
        = ∏ p : (i : Fin C.length) × Fin (D i).length,
            (v p.1 p.2 : Langlands.GeneralLinear ((D p.1).size p.2) F → ℂ)
              (Geometric.flattenedLeviProductEquiv F C D x p.1 p.2) :=
          (Fintype.prod_sigma' (fun i j => (v i j : Langlands.GeneralLinear ((D i).size j) F → ℂ)
            (Geometric.flattenedLeviProductEquiv F C D x i j))).symm
      _ = _ := (Fintype.prod_equiv (C.flattenBlockEquiv D).symm _ _ fun q => by
            simp only [Geometric.flattenedLeviProductEquiv_apply_symm]).symm
  rw [e]
  exact Submodule.subset_span
    ⟨fun q => v ((C.flattenBlockEquiv D).symm q).1 ((C.flattenBlockEquiv D).symm q).2, rfl⟩

open StageTensor in
/-- **Slices along the flattened shape of induced functions.** For `Φ` in the tensor product of
the block inductions `I_{D_i}(ρ_i, s|_i - z_i)`, the function
`x ↦ (∏_i χ_{D_i, s|_i - z_i}(x_i))⁻¹ Φ(x h)` on the flattened Levi lies in the tensor product
of the flattened blocks. -/
theorem flatten_slice_mem_leviProduct {ρ : ∀ i, Blocks F (D i)}
    {s : Fin (C.flatten D).length → ℂ} {z : Fin C.length → ℂ} {Φ : C.Levi F → ℂ}
    (hΦ : Φ ∈ RealLeviProducts.prodSpan fun i =>
      inducedSpace (ρ i) fun j => s (C.flattenBlockEquiv D ⟨i, j⟩) - z i)
    (h : C.Levi F) :
    (fun x : (C.flatten D).Levi F =>
      (∏ i, inducingCharacter (D i) (fun j => s (C.flattenBlockEquiv D ⟨i, j⟩) - z i)
        (Geometric.flattenedLeviProductEquiv F C D x i))⁻¹ * Φ (coarseLevi D x * h)) ∈
      leviProduct (flattenBlocks D ρ) := by
  induction hΦ using prodSpan_induction with
  | hprod v hv =>
    convert prod_mem_leviProduct_flatten (ρ := ρ) (φ := fun i =>
      slice (D i) (fun j => s (C.flattenBlockEquiv D ⟨i, j⟩) - z i) (v i) (h i))
      (fun i => ((hv i).2 []).2 (h i)) using 1
    funext x
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    rfl
  | hzero =>
    simp only [Pi.zero_apply, mul_zero]
    exact (leviProduct _).zero_mem
  | hadd φ ψ _ _ h₁ h₂ =>
    simp only [Pi.add_apply, mul_add]
    exact (leviProduct _).add_mem h₁ h₂
  | hsmul a φ _ h₁ =>
    convert (leviProduct _).smul_mem a h₁ using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Flatten

/-! ### Compact equivariance and `K`-finiteness -/

open StageTensor in
/-- `⊗_i T_i` commutes with right translation by compact Levi elements on slices in the span of
products of the `Z_i`, when every `T_i` commutes with unitary right translations on `Z_i`. -/
theorem isSliceEquivariant_tensorMap {z : Fin C.length → ℂ}
    {Z : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ)}
    {T : ∀ i, (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hTK : ∀ i, ∀ v ∈ Z i, ∀ k ∈ unitaryCompact F (C.size i),
      T i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k v) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k (T i v))
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ∀ κ ∈ unitaryCompact F N, slice C z f κ ∈ RealLeviProducts.prodSpan Z) :
    IsSliceEquivariant C z (tensorMap T) f := fun κ hκ k hk =>
  tensorMap_comp_map (fun i x => x * k i) (fun i v hv => hTK i v hv (k i) (hk i)) (hf κ hκ)

/-- The induced map preserves `K`-finiteness. -/
theorem stageMap_mem_kFiniteVectors {z : Fin C.length → ℂ}
    {L : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : IsSliceEquivariant C z L f)
    (hfK : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N)) :
    stageMap C z L f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N) := by
  rw [mem_kFiniteVectors_iff] at hfK ⊢
  have h : Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        (stageMap C z L f)) ≤
      (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
          (k : Langlands.GeneralLinear N F) f)).map (stageMap C z L) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    funext g
    exact (stageMap_mul_compact hf g k.2).symm
  exact Submodule.finiteDimensional_of_le h

/-! ### Membership -/

open StageTensor in
/-- **The induced map lands in the induced space of the flattened shape.** Let `V` be a space
of smooth functions on `GL_N(F)`, stable under unitary right translations and right
derivatives, left invariant under the unipotent radical of `C`, and whose `K`-finite functions
have slices at unitary points in the span of products of spaces `Z_i` of smooth functions.
Let `T_i` send `Z_i` into the block induction `I_{D_i}(ρ_i, s|_i - z_i)` and commute on `Z_i`
with unitary right translations and right derivatives. Then `stageMap C z (⊗_i T_i)` sends the
`K`-finite functions of `V` into the `K`-finite functions of `I_{C.flatten D}(ρ, s)`. -/
theorem stageMap_mem_inducedKFinite {z : Fin C.length → ℂ} {D : BlockRefinement C}
    {ρ : ∀ i, Blocks F (D i)} {s : Fin (C.flatten D).length → ℂ}
    {Z : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ)}
    {T : ∀ i, (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hT : ∀ i, ∀ v ∈ Z i,
      T i v ∈ inducedSpace (ρ i) fun j => s (C.flattenBlockEquiv D ⟨i, j⟩) - z i)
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
    stageMap C z (tensorMap T) f ∈ inducedKFinite (flattenBlocks D ρ) s := by
  have hTZ : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ (T i v) :=
    fun i v hv => (hT i v hv).1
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
  -- the finite-dimensional space of the slices at unitary points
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
  -- derivatives commute with the induced map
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
  -- covariance of the induced map of every `K`-finite function of `V`
  have hcov : ∀ f' ∈ kFiniteFunctions V (unitaryCompact F N),
      stageMap C z (tensorMap T) f' ∈ covariantFunctions (flattenBlocks D ρ) s := by
    intro f' hf'
    have hY : ∀ κ ∈ unitaryCompact F N, tensorMap T (slice C z f' κ) ∈
        RealLeviProducts.prodSpan fun i =>
          inducedSpace (ρ i) fun j => s (C.flattenBlockEquiv D ⟨i, j⟩) - z i :=
      fun κ hκ => tensorMap_mem_prodSpan hT (hVZ f' hf' κ hκ)
    refine ⟨fun u hu g => stageMap_unipotent (heq f' hf') (fun κ hκ n hn m => ?_) hu g,
      fun g => ?_⟩
    · exact prodSpan_apply_map (fun i x => n i * x) (fun i v hv x => (hv.2 []).1 (n i) (hn i) x)
        (hY κ hκ) m
    · rw [iwasawa_eq C g]
      have hmem := flatten_slice_mem_leviProduct (ρ := ρ) (hY _ (iwasawaCompact C g).2)
        (C.leviProjection F (iwasawaParabolic C g))
      convert (leviProduct _).smul_mem
        (inducingCharacter C z (C.leviProjection F (iwasawaParabolic C g))) hmem using 1
      funext x
      rw [slice_flatten_stageMap (heq f' hf') s _ (iwasawaCompact C g).2 x]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  refine ⟨⟨?_, fun Xs => ?_⟩, ?_⟩
  · obtain ⟨W, hWf, hWZ, hWs⟩ := hW f hf
    exact contMDiff_stageMap (heq f hf) (hVs f hf.1) W hWs fun w hw =>
      (isLeviSmooth_inducingCharacter (F := F) C z).mul (isLeviSmooth_tensorMap hTZ (hWZ hw))
  · rw [hcomm Xs]
    exact hcov _ (hit Xs)
  · exact stageMap_mem_kFiniteVectors (heq f hf) hf.2

end Langlands.NormalizedIntertwining.Archimedean.Stages
