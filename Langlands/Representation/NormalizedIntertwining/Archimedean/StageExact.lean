import Langlands.Representation.NormalizedIntertwining.Archimedean.StageAlgebra
import Langlands.Representation.Archimedean.UnitaryFiniteAveraging
import Langlands.Group.ClosedPolarCompact

/-!
# Exactness of induction in stages

A class of functions on `GL_N(F)` described by their slices along a block shape `C` is stable
under right derivatives; for slices in block inductions of a refinement it lies in the induced
space of the flattened shape. With equivariant sections over the compact groups this gives the
images of induced maps. See the paired Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Geometric (BlockRefinement)

variable {F : Type} [RCLike F] {N : ℕ} {C : BlockShape N}

/-! ### Product spans -/

theorem leviSpan_eq_prodSpan (U : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ)) :
    LeviTensor.leviSpan U = RealLeviProducts.prodSpan U := by
  unfold LeviTensor.leviSpan RealLeviProducts.prodSpan
  congr 1
  ext φ
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨fun i => v i, fun i => (v i).2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨fun i => ⟨v i, hv i⟩, rfl⟩

open StageTensor in
/-- Applying in one variable a map that preserves the factor space preserves the span of
products. -/
theorem partialApply_mem_prodSpan {c : ℕ} {α : Fin c → Type}
    {Z : ∀ j, Submodule ℂ (α j → ℂ)} (j : Fin c) {A : (α j → ℂ) →ₗ[ℂ] (α j → ℂ)}
    (hA : ∀ v ∈ Z j, A v ∈ Z j) {φ : (∀ i, α i) → ℂ} (hφ : φ ∈ RealLeviProducts.prodSpan Z) :
    partialApply j A φ ∈ RealLeviProducts.prodSpan Z := by
  induction hφ using prodSpan_induction with
  | hprod v hv =>
    rw [partialApply_prod]
    refine prod_mem_prodSpan fun i => ?_
    by_cases h : i = j
    · subst h
      rw [Function.update_self]
      exact hA _ (hv i)
    · rw [Function.update_of_ne h]
      exact hv i
  | hzero => rw [map_zero]; exact Submodule.zero_mem _
  | hadd φ ψ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | hsmul a φ _ h₁ => rw [map_smul]; exact Submodule.smul_mem _ a h₁

/-! ### Functions described by their slices -/

/-- Smooth `K`-finite functions on `GL_N(F)`, left invariant under the unipotent radical of `C`,
whose slices along `C` at unitary points lie in the span of products of the spaces `Z_i`. -/
structure IsSliceClass (z : Fin C.length → ℂ)
    (Z : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ))
    (f : Langlands.GeneralLinear N F → ℂ) : Prop where
  smooth : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f
  kFinite : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
    (unitaryCompact F N)
  unipotent : ∀ u ∈ C.unipotentSubgroup F, ∀ g, f (u * g) = f g
  slice_mem : ∀ κ ∈ unitaryCompact F N, slice C z f κ ∈ RealLeviProducts.prodSpan Z

variable {z : Fin C.length → ℂ} {Z : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ)}

/-- The span of the right `K`-translates of a function. -/
abbrev translatesSpan (f : Langlands.GeneralLinear N F → ℂ) :
    Submodule ℂ (Langlands.GeneralLinear N F → ℂ) :=
  Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F) f)

theorem translatesSpan_stable (f : Langlands.GeneralLinear N F → ℂ)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) {w}
    (hw : w ∈ translatesSpan f) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k w ∈ translatesSpan f := by
  have hle : translatesSpan f ≤
      (translatesSpan f).comap (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k', rfl⟩
    refine Submodule.subset_span ⟨⟨k * k', mul_mem hk k'.2⟩, ?_⟩
    simp only [map_mul, Module.End.mul_apply]
  exact hle hw

theorem self_mem_translatesSpan (f : Langlands.GeneralLinear N F → ℂ) : f ∈ translatesSpan f := by
  have h := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
      (k : Langlands.GeneralLinear N F) f) 1)
  simpa using h

theorem smooth_of_mem_translatesSpan {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) {w} (hw : w ∈ translatesSpan f) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ w := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨k, rfl⟩ := hw
    exact hf.comp contMDiff_mul_right
  | zero => exact contMDiff_const
  | add a b _ _ ha hb => exact ha.add hb
  | smul a b _ hb =>
    exact ((a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hb

/-- The slices at `1` of the functions of the span of the right `K`-translates of `f` lie in
the span of products of the `Z_i`. -/
theorem slice_one_mem_of_mem_translatesSpan {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ∀ κ ∈ unitaryCompact F N, slice C z f κ ∈ RealLeviProducts.prodSpan Z) {w}
    (hw : w ∈ translatesSpan f) : slice C z w 1 ∈ RealLeviProducts.prodSpan Z := by
  have hle : translatesSpan f ≤ (RealLeviProducts.prodSpan Z).comap (sliceMap C z 1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change slice C z (fun x => f (x * (k : Langlands.GeneralLinear N F))) 1 ∈
      RealLeviProducts.prodSpan Z
    rw [← slice_mul_right, one_mul]
    exact hf _ k.2
  exact hle hw

theorem IsSliceClass.rightTranslation {f : Langlands.GeneralLinear N F → ℂ}
    (hf : IsSliceClass z Z f) {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    IsSliceClass z Z (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f) where
  smooth := hf.smooth.comp contMDiff_mul_right
  kFinite := (rightTranslation_mem_kFiniteFunctions ⊤ _ (fun _ _ _ _ => Submodule.mem_top)
    ⟨Submodule.mem_top, hf.kFinite⟩ hk).2
  unipotent u hu g := by
    change f (u * g * k) = f (g * k)
    rw [mul_assoc]
    exact hf.unipotent u hu _
  slice_mem κ hκ := by
    change slice C z (fun x => f (x * k)) κ ∈ _
    rw [← slice_mul_right]
    exact hf.slice_mem _ (mul_mem hκ hk)

theorem rightDerivative_add_dir {f : Langlands.GeneralLinear N F → ℂ}
    (X Y : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) (X + Y) f =
      rightDerivative (matrixModel F N) X f + rightDerivative (matrixModel F N) Y f := by
  funext g
  simp only [rightDerivative, map_add, Pi.add_apply]

/-- **The slice at `1` of a right derivative.** For `f` in the class, the slice at `1` of
`R(Y) f` lies in the span of products of the `Z_i`, when the `Z_i` consist of smooth functions
and are stable under right derivatives. -/
theorem IsSliceClass.slice_one_rightDerivative_mem
    (hZs : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hZR : ∀ i, ∀ v ∈ Z i, ∀ X, rightDerivative (matrixModel F (C.size i)) X v ∈ Z i)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : IsSliceClass z Z f)
    (Y : Matrix (Fin N) (Fin N) F) :
    slice C z (rightDerivative (matrixModel F N) Y f) 1 ∈ RealLeviProducts.prodSpan Z := by
  set c := LeviTensor.compactPart C Y with hc_def
  have hsplit : Y = (Y - c) + c := by abel
  rw [hsplit, rightDerivative_add_dir]
  change sliceMap C z 1 (rightDerivative (matrixModel F N) (Y - c) f +
    rightDerivative (matrixModel F N) c f) ∈ _
  rw [map_add]
  refine Submodule.add_mem _ ?_ ?_
  · -- the block upper triangular part
    have hZ : (Y - c).BlockTriangular C.coordinateBlock :=
      LeviTensor.blockTriangular_sub_compactPart C Y
    obtain ⟨c₀, hc₀⟩ := LeviTensor.exists_hasDerivAt_inducingCharacter z hZ
    choose D hD using fun i => LeviTensor.exists_linear_rightDerivative (Z i) (hZs i)
      (LeviTensor.diagBlock C (Y - c) i)
    have hφ : slice C z f 1 ∈ LeviTensor.leviSpan Z := by
      rw [leviSpan_eq_prodSpan]
      exact hf.slice_mem 1 (one_mem _)
    have key : ∀ m : C.Levi F, slice C z (rightDerivative (matrixModel F N) (Y - c) f) 1 m =
        c₀ * slice C z f 1 m + ∑ i, LeviTensor.coordApply i (D i) (slice C z f 1) m := by
      intro m
      have hL := LeviTensor.hasDerivAt_mul_expCurve hf.smooth (C.leviEmbedding F m) (Y - c)
      have hT := LeviTensor.hasDerivAt_inducingCharacter_mul z hZs hZ hD hφ m hc₀
      have e : (fun t => f (C.leviEmbedding F m * LeviTensor.expCurve F (Y - c) t)) =
          fun t => inducingCharacter C z (m * LeviTensor.leviExpCurve C hZ t) *
            slice C z f 1 (m * LeviTensor.leviExpCurve C hZ t) := by
        funext t
        have hq : C.leviEmbedding F m * LeviTensor.expCurve F (Y - c) t =
            ((C.leviInParabolic F m * ⟨LeviTensor.expCurve F (Y - c) t,
              LeviTensor.expCurve_mem_parabolic C hZ t⟩ : C.parabolic F) :
                Langlands.GeneralLinear N F) * 1 := by
          rw [mul_one, Subgroup.coe_mul, C.leviInParabolic_val]
        rw [hq, apply_parabolic_mul_of_unipotent C z hf.unipotent, map_mul,
          BlockShape.leviProjection_section]
        rfl
      rw [e] at hL
      have h := hL.unique hT
      show (inducingCharacter C z m)⁻¹ *
        rightDerivative (matrixModel F N) (Y - c) f (C.leviEmbedding F m * 1) = _
      rw [mul_one, h, ← mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero z m), one_mul]
    have he : slice C z (rightDerivative (matrixModel F N) (Y - c) f) 1 =
        c₀ • slice C z f 1 + ∑ i, StageTensor.partialApply i (D i) (slice C z f 1) := by
      funext m
      rw [key m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rfl
    change slice C z (rightDerivative (matrixModel F N) (Y - c) f) 1 ∈ _
    rw [he]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hf.slice_mem 1 (one_mem _)))
      (Submodule.sum_mem _ fun i _ => partialApply_mem_prodSpan i (fun v hv => ?_)
        (hf.slice_mem 1 (one_mem _)))
    rw [hD i v hv]
    exact hZR i v hv _
  · -- the compact part
    have hfin : FiniteDimensional ℂ (translatesSpan f) :=
      (mem_kFiniteVectors_iff _ _ _).mp hf.kFinite
    have hmem := (LeviTensor.hasDerivAt_linear_translate hf.smooth (V := translatesSpan f) c
      fun t => Submodule.subset_span ⟨⟨_, LeviTensor.expCurve_mem_unitaryCompact
        (LeviTensor.compactPart_mem_skewAdjoint C Y) t⟩, rfl⟩).1
    exact slice_one_mem_of_mem_translatesSpan hf.slice_mem hmem

/-- **The class is stable under right derivatives.** -/
theorem IsSliceClass.derivative
    (hZs : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hZR : ∀ i, ∀ v ∈ Z i, ∀ X, rightDerivative (matrixModel F (C.size i)) X v ∈ Z i)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : IsSliceClass z Z f)
    (X : Matrix (Fin N) (Fin N) F) :
    IsSliceClass z Z (rightDerivative (matrixModel F N) X f) where
  smooth := contMDiff_rightDerivative hf.smooth X
  kFinite := rightDerivative_mem_kFiniteVectors (translatesSpan f) _
    (fun _ hw => smooth_of_mem_translatesSpan hf.smooth hw)
    (fun _ hk _ hw => translatesSpan_stable f hk hw)
    ⟨self_mem_translatesSpan f, hf.kFinite⟩ X
  unipotent u hu g :=
    LeviTensor.rightDerivative_invariant hf.smooth (hf.unipotent u hu) X g
  slice_mem κ hκ := by
    have h := (hf.rightTranslation hκ).slice_one_rightDerivative_mem hZs hZR
      ((κ : Matrix (Fin N) (Fin N) F) * X *
        ((κ⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F))
    rw [← rightTranslation_rightDerivative hf.smooth X κ] at h
    change slice C z (fun x => rightDerivative (matrixModel F N) X f (x * κ)) 1 ∈ _ at h
    rwa [← slice_mul_right, one_mul] at h

theorem IsSliceClass.iteratedDerivative
    (hZs : ∀ i, ∀ v ∈ Z i, ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ v)
    (hZR : ∀ i, ∀ v ∈ Z i, ∀ X, rightDerivative (matrixModel F (C.size i)) X v ∈ Z i)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : IsSliceClass z Z f)
    (Xs : List (Matrix (Fin N) (Fin N) F)) :
    IsSliceClass z Z (iteratedRightDerivative F Xs f) := by
  induction Xs with
  | nil => exact hf
  | cons X Xs ih => exact ih.derivative hZs hZR X

/-- A function left invariant under the unipotent radical of `C` is its own induced map for
the identity. -/
theorem eq_stageMap_id {f : Langlands.GeneralLinear N F → ℂ}
    (hU : ∀ u ∈ C.unipotentSubgroup F, ∀ g, f (u * g) = f g) :
    f = stageMap C z LinearMap.id f := by
  funext x
  conv_lhs => rw [iwasawa_eq C x]
  rw [apply_parabolic_mul_of_unipotent C z hU]
  rfl

theorem isSliceEquivariant_id (f : Langlands.GeneralLinear N F → ℂ) :
    IsSliceEquivariant C z LinearMap.id f :=
  fun _ _ _ _ => rfl

/-- **Functions of the class lie in the induced space of the flattened shape.** If the slices
of `f` at unitary points lie in the span of products of the block inductions
`I_{D_i}(π_i, s|_i - z_i)`, then `f` is a `K`-finite function of `I_{C.flatten D}(π, s)`. -/
theorem IsSliceClass.mem_inducedKFinite {D : BlockRefinement C} {π : ∀ i, Blocks F (D i)}
    {s : Fin (C.flatten D).length → ℂ} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : IsSliceClass z
      (fun i => inducedSpace (π i) fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i) f) :
    f ∈ inducedKFinite (flattenBlocks D π) s := by
  have hcov : ∀ g : Langlands.GeneralLinear N F → ℂ,
      IsSliceClass z (fun i => inducedSpace (π i) fun a =>
        s (C.flattenBlockEquiv D ⟨i, a⟩) - z i) g →
      g ∈ covariantFunctions (flattenBlocks D π) s := by
    intro g hg
    have e := eq_stageMap_id (z := z) hg.unipotent
    refine ⟨fun u hu x => ?_, fun x => ?_⟩
    · rw [e]
      refine stageMap_unipotent (isSliceEquivariant_id g) (fun κ hκ n hn m => ?_) hu x
      exact prodSpan_apply_map (fun i x => n i * x)
        (fun i v hv x => (hv.2 []).1 (n i) (hn i) x) (hg.slice_mem κ hκ) m
    · rw [e, iwasawa_eq C x]
      have hκ := (iwasawaCompact C x).2
      have hmem := flatten_slice_mem_leviProduct (ρ := π) (hg.slice_mem _ hκ)
        (C.leviProjection F (iwasawaParabolic C x))
      convert (leviProduct _).smul_mem
        (inducingCharacter C z (C.leviProjection F (iwasawaParabolic C x))) hmem using 1
      funext y
      rw [slice_flatten_stageMap (isSliceEquivariant_id g) s _ hκ y]
      simp only [Pi.smul_apply, smul_eq_mul, LinearMap.id_apply]
      ring
  have hZs : ∀ i, ∀ v ∈ inducedSpace (π i) (fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i),
      ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ v := fun _ _ hv => hv.1
  have hZR : ∀ i, ∀ v ∈ inducedSpace (π i) (fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i),
      ∀ X, rightDerivative (matrixModel F (C.size i)) X v ∈
        inducedSpace (π i) (fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i) :=
    fun _ _ hv X => rightDerivative_mem_inducedSpace hv X
  exact ⟨⟨hf.smooth, fun Xs => hcov _ (hf.iteratedDerivative hZs hZR Xs)⟩, hf.kFinite⟩

/-! ### Equivariant sections over compact groups -/

section CompactSection

open MeasureTheory

/-- **Equivariant sections over a compact group.** A surjective intertwining map between
finite-dimensional continuous representations of a compact group has an intertwining linear
section: average a linear section over the normalized Haar measure. -/
theorem exists_equivariant_section {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρV : Representation ℂ G V) (ρW : Representation ℂ G W)
    (hcV : ∀ v (ℓ : V →ₗ[ℂ] ℂ), Continuous fun g => ℓ (ρV g v))
    (hcW : ∀ w (ℓ : W →ₗ[ℂ] ℂ), Continuous fun g => ℓ (ρW g w))
    (p : V →ₗ[ℂ] W) (hp : ∀ g v, p (ρV g v) = ρW g (p v)) (hsurj : Function.Surjective p) :
    ∃ s : W →ₗ[ℂ] V, (∀ g w, s (ρW g w) = ρV g (s w)) ∧ ∀ w, p (s w) = w := by
  classical
  let _ : NormedAddCommGroup V := coordinateNormedAddCommGroup V
  let _ : NormedSpace ℂ V := coordinateNormedSpace V
  let _ : NormedAddCommGroup W := coordinateNormedAddCommGroup W
  let _ : NormedSpace ℂ W := coordinateNormedSpace W
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  obtain ⟨s₀, hs₀⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hps : ∀ x, p (s₀ x) = x := fun x => LinearMap.congr_fun hs₀ x
  let K₀ : TopologicalSpace.PositiveCompacts G := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure G := Measure.haarMeasure K₀
  have hμ : μ Set.univ = 1 := Measure.haarMeasure_self
  let I : W → G → V := fun w g => ρV g (s₀ (ρW g⁻¹ w))
  have hI : ∀ w, Continuous (I w) := by
    intro w
    refine continuous_of_continuous_coeff fun ℓ => ?_
    let b := Module.finBasis ℂ W
    have e : (fun g => ℓ (I w g)) =
        fun g => ∑ i, b.coord i (ρW g⁻¹ w) * ℓ (ρV g (s₀ (b i))) := by
      funext g
      simp only [I]
      conv_lhs => rw [← b.sum_repr (ρW g⁻¹ w)]
      simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    rw [e]
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((hcW w (b.coord i)).comp continuous_inv).mul (hcV _ ℓ)
  have hInt : ∀ w, Integrable (I w) μ := fun w =>
    (hI w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let s : W →ₗ[ℂ] V :=
    { toFun := fun w => ∫ g, I w g ∂μ
      map_add' := fun w₁ w₂ => by
        rw [← integral_add (hInt w₁) (hInt w₂)]
        congr 1
        funext g
        simp only [I, map_add]
      map_smul' := fun a w => by
        rw [RingHom.id_apply, ← integral_smul]
        congr 1
        funext g
        simp only [I, map_smul] }
  refine ⟨s, fun h w => ?_, fun w => ?_⟩
  · change ∫ g, I (ρW h w) g ∂μ = ρV h (∫ g, I w g ∂μ)
    have hinv := integral_mul_left_eq_self (μ := μ) (fun g => I (ρW h w) g) h
    rw [← hinv]
    have e : (fun g => I (ρW h w) (h * g)) =
        fun g => (LinearMap.toContinuousLinearMap (ρV h)) (I w g) := by
      funext g
      simp only [I, LinearMap.coe_toContinuousLinearMap', mul_inv_rev, map_mul,
        Module.End.mul_apply, Representation.inv_self_apply]
    rw [e, ContinuousLinearMap.integral_comp_comm _ (hInt w)]
    rfl
  · change p (∫ g, I w g ∂μ) = w
    have e : (fun g => p (I w g)) = fun _ => w := by
      funext g
      simp only [I, hp, hps]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have h1 := ContinuousLinearMap.integral_comp_comm (LinearMap.toContinuousLinearMap p) (hInt w)
    rw [LinearMap.coe_toContinuousLinearMap'] at h1
    rw [← h1, e, integral_const]
    simp [Measure.real, hμ]

end CompactSection

/-! ### Equivariant sections of block maps -/

section BlockSection

theorem isCompact_unitaryCompact' (n : ℕ) :
    IsCompact (unitaryCompact F n : Set (Langlands.GeneralLinear n F)) := by
  have h := Langlands.Group.MatrixPolarCompact.isCompact_unitarySubgroup
    (MonoidHom.id (Langlands.GeneralLinear n F)) Topology.IsClosedEmbedding.id
  convert h using 1
  ext g
  exact (Langlands.Group.MatrixPolarCompact.mem_unitarySubgroup
    (MonoidHom.id (Langlands.GeneralLinear n F)) g).symm

instance compactSpace_unitaryCompact' (n : ℕ) : CompactSpace (unitaryCompact F n) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryCompact' n)

/-- Right translation by `K` on functions on `GL_n(F)`. -/
noncomputable abbrev compactTranslation (n : ℕ) :
    Representation ℂ (unitaryCompact F n) (Langlands.GeneralLinear n F → ℂ) :=
  (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F)).comp (unitaryCompact F n).subtype

/-- Coefficients of right translation on a finite-dimensional space of continuous functions are
continuous. -/
theorem continuous_coeff_compactTranslation {n : ℕ}
    (U : Subrepresentation (compactTranslation (F := F) n)) [FiniteDimensional ℂ U.toSubmodule]
    (hU : ∀ u ∈ U.toSubmodule, Continuous u) (u : U.toSubmodule)
    (ℓ : U.toSubmodule →ₗ[ℂ] ℂ) :
    Continuous fun k => ℓ (U.toRepresentation k u) := by
  obtain ⟨ι, _, x, e, he, hrep⟩ := RealLeviProducts.exists_interp U.toSubmodule
  have hk : ∀ k : unitaryCompact F n, U.toRepresentation k u =
      ∑ a, (u : Langlands.GeneralLinear n F → ℂ) (x a * k) • (⟨e a, he a⟩ : U.toSubmodule) := by
    intro k
    apply Subtype.ext
    rw [Submodule.coe_sum]
    have h := hrep _ (U.toRepresentation k u).2
    rw [h]
    rfl
  simp only [hk, map_sum, map_smul, smul_eq_mul]
  refine continuous_finsetSum _ fun a _ => Continuous.mul ?_ continuous_const
  exact (hU _ u.2).comp (continuous_const.mul continuous_subtype_val)

/-- **Equivariant sections of block maps.** Let `Z` be a space of continuous `K`-finite functions
on `GL_n(F)` stable under right translation by `K`, `A` a map commuting with right translation by
`K` on `Z`, `V` a finite-dimensional `K`-stable space of continuous functions, and `T` a map
commuting with right translation by `K` on `V`, with continuous values in `A(Z)`. Then there is a
linear map `σ` sending `V` into `Z`, commuting with right translation by `K` on `V`, with
`A ∘ σ = T` on `V`. -/
theorem exists_block_section {n : ℕ} {Z V : Submodule ℂ (Langlands.GeneralLinear n F → ℂ)}
    (hZs : ∀ u ∈ Z, Continuous u)
    (hZK : ∀ k ∈ unitaryCompact F n, ∀ u ∈ Z,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k u ∈ Z)
    (hZfin : ∀ u ∈ Z, u ∈ kFiniteVectors (Whittaker.rightTranslation ℂ
      (Langlands.GeneralLinear n F)) (unitaryCompact F n))
    [FiniteDimensional ℂ V]
    (hVK : ∀ k ∈ unitaryCompact F n, ∀ v ∈ V,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k v ∈ V)
    {A T : (Langlands.GeneralLinear n F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear n F → ℂ)}
    (hA : ∀ k ∈ unitaryCompact F n, ∀ u ∈ Z,
      A (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k u) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k (A u))
    (hT : ∀ k ∈ unitaryCompact F n, ∀ v ∈ V,
      T (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k v) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k (T v))
    (hTA : ∀ v ∈ V, ∃ u ∈ Z, A u = T v) (hTs : ∀ v ∈ V, Continuous (T v)) :
    ∃ σ : (Langlands.GeneralLinear n F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear n F → ℂ),
      ∀ v ∈ V, σ v ∈ Z ∧ A (σ v) = T v ∧ ∀ k ∈ unitaryCompact F n,
        σ (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k v) =
          Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k (σ v) := by
  classical
  let R := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F)
  -- the image `T(V)` and preimages of a basis
  let Tv : Submodule ℂ (Langlands.GeneralLinear n F → ℂ) := V.map T
  have hTvK : ∀ k ∈ unitaryCompact F n, ∀ y ∈ Tv, R k y ∈ Tv := by
    rintro k hk _ ⟨v, hv, rfl⟩
    exact ⟨_, hVK k hk v hv, hT k hk v hv⟩
  let b := Module.finBasis ℂ Tv
  have hb : ∀ j, ∃ u ∈ Z, A u = (b j : Langlands.GeneralLinear n F → ℂ) := by
    intro j
    obtain ⟨v, hv, hvb⟩ := (b j).2
    obtain ⟨u, hu, hAu⟩ := hTA v hv
    exact ⟨u, hu, hAu.trans hvb⟩
  choose u hu hAu using hb
  let S : Fin (Module.finrank ℂ Tv) → Submodule ℂ (Langlands.GeneralLinear n F → ℂ) := fun j =>
    Submodule.span ℂ (Set.range fun k : unitaryCompact F n => R k (u j))
  have hSfin : ∀ j, FiniteDimensional ℂ (S j) := fun j =>
    (mem_kFiniteVectors_iff _ _ _).mp (hZfin _ (hu j))
  let U : Submodule ℂ (Langlands.GeneralLinear n F → ℂ) :=
    Submodule.span ℂ (Set.range fun p : Fin (Module.finrank ℂ Tv) × unitaryCompact F n =>
      R p.2 (u p.1))
  have hUS : U ≤ ⨆ j, S j := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, k⟩, rfl⟩
    exact (le_iSup S j) (Submodule.subset_span ⟨k, rfl⟩)
  have hUfin : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUS
  have hUZ : U ≤ Z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, k⟩, rfl⟩
    exact hZK _ k.2 _ (hu j)
  have hUK : ∀ k ∈ unitaryCompact F n, ∀ x ∈ U, R k x ∈ U := by
    intro k hk
    have hle : U ≤ U.comap (R k) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨j, k'⟩, rfl⟩
      refine Submodule.subset_span ⟨⟨j, ⟨k * k', mul_mem hk k'.2⟩⟩, ?_⟩
      simp only [R, map_mul, Module.End.mul_apply]
    exact fun x hx => hle hx
  have hu1 : ∀ j, u j ∈ U := fun j => by
    have h := Submodule.subset_span (R := ℂ) (Set.mem_range_self
      (f := fun p : Fin (Module.finrank ℂ Tv) × unitaryCompact F n => R p.2 (u p.1)) (j, 1))
    simpa [R] using h
  let U' : Submodule ℂ (Langlands.GeneralLinear n F → ℂ) := U ⊓ Tv.comap A
  have hU'fin : FiniteDimensional ℂ U' := Submodule.finiteDimensional_of_le inf_le_left
  have hU'K : ∀ k ∈ unitaryCompact F n, ∀ x ∈ U', R k x ∈ U' := by
    intro k hk x hx
    refine ⟨hUK k hk x hx.1, ?_⟩
    change A (R k x) ∈ Tv
    rw [hA k hk x (hUZ hx.1)]
    exact hTvK k hk _ hx.2
  -- the representations
  let ρU : Subrepresentation (compactTranslation (F := F) n) :=
    ⟨U', fun k _ hx => hU'K _ k.2 _ hx⟩
  let ρT : Subrepresentation (compactTranslation (F := F) n) :=
    ⟨Tv, fun k _ hy => hTvK _ k.2 _ hy⟩
  have hρUfin : FiniteDimensional ℂ ρU.toSubmodule := hU'fin
  have hρTfin : FiniteDimensional ℂ ρT.toSubmodule := inferInstanceAs (FiniteDimensional ℂ Tv)
  let p : ρU.toSubmodule →ₗ[ℂ] ρT.toSubmodule :=
    (A ∘ₗ U'.subtype).codRestrict Tv fun x => x.2.2
  have hp : ∀ k x, p (ρU.toRepresentation k x) = ρT.toRepresentation k (p x) := by
    intro k x
    apply Subtype.ext
    exact hA _ k.2 _ (hUZ x.2.1)
  have hpsurj : Function.Surjective p := by
    intro y
    have huU' : ∀ j, u j ∈ U' := fun j => ⟨hu1 j, by
      change A (u j) ∈ Tv
      rw [hAu]
      exact (b j).2⟩
    refine ⟨∑ j, b.repr y j • ⟨u j, huU' j⟩, ?_⟩
    · apply Subtype.ext
      simp only [p, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
      conv_rhs => rw [← b.sum_repr y]
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact hAu j
  let _ : MeasurableSpace (unitaryCompact F n) := borel _
  have _ : BorelSpace (unitaryCompact F n) := ⟨rfl⟩
  obtain ⟨σ₁, hσ₁K, hσ₁p⟩ := exists_equivariant_section ρU.toRepresentation ρT.toRepresentation
    (continuous_coeff_compactTranslation ρU fun x hx => hZs x (hUZ hx.1))
    (continuous_coeff_compactTranslation ρT fun y hy => by
      obtain ⟨v, hv, rfl⟩ := hy
      exact hTs v hv)
    p hp hpsurj
  let Tres : V →ₗ[ℂ] ρT.toSubmodule := (T ∘ₗ V.subtype).codRestrict Tv fun v => ⟨v, v.2, rfl⟩
  obtain ⟨σ, hσ⟩ := LinearMap.exists_extend (U'.subtype ∘ₗ σ₁ ∘ₗ Tres)
  have hσv : ∀ v (hv : v ∈ V), σ v = (σ₁ (Tres ⟨v, hv⟩) : Langlands.GeneralLinear n F → ℂ) :=
    fun v hv => LinearMap.congr_fun hσ ⟨v, hv⟩
  refine ⟨σ, fun v hv => ⟨?_, ?_, fun k hk => ?_⟩⟩
  · rw [hσv v hv]
    exact hUZ (σ₁ (Tres ⟨v, hv⟩)).2.1
  · rw [hσv v hv]
    have h := congrArg Subtype.val (hσ₁p (Tres ⟨v, hv⟩))
    exact h
  · rw [hσv _ (hVK k hk v hv), hσv v hv]
    have hT' : Tres ⟨R k v, hVK k hk v hv⟩ = ρT.toRepresentation ⟨k, hk⟩ (Tres ⟨v, hv⟩) :=
      Subtype.ext (hT k hk v hv)
    rw [hT', hσ₁K]
    rfl

end BlockSection

/-! ### Exactness -/

/-- Induced maps only depend on the values of `L` on the slices at unitary points. -/
theorem stageMap_congr {L₁ L₂ : (C.Levi F → ℂ) →ₗ[ℂ] (C.Levi F → ℂ)}
    {f : Langlands.GeneralLinear N F → ℂ}
    (h : ∀ κ ∈ unitaryCompact F N, L₁ (slice C z f κ) = L₂ (slice C z f κ)) :
    stageMap C z L₁ f = stageMap C z L₂ f := by
  funext g
  change inducingCharacter C z (C.leviProjection F (iwasawaParabolic C g)) *
      L₁ (slice C z f (iwasawaCompact C g)) (C.leviProjection F (iwasawaParabolic C g)) =
    inducingCharacter C z (C.leviProjection F (iwasawaParabolic C g)) *
      L₂ (slice C z f (iwasawaCompact C g)) (C.leviProjection F (iwasawaParabolic C g))
  rw [h _ (iwasawaCompact C g).2]

open StageTensor in
/-- **Exactness of induction in stages.** Let `A_i` commute with right translation by `K_i` on
the `K`-finite functions of `I_{D_i}(π_i, s|_i - t_i)`, and let `T_i` commute with right
translation by `K_i` on the `K`-finite functions of the block `J_i`, with continuous values in
the image under `A_i`. Then every value `stageMap C t (⊗_i T_i) h`, `h ∈ I(J, t)` `K`-finite, is
a value `stageMap C t (⊗_i A_i) f` with `f` a `K`-finite function of `I_{C.flatten D}(π, s)`. -/
theorem exists_stageMap_lift {J : Blocks F C} {t : Fin C.length → ℂ} {D : BlockRefinement C}
    {π : ∀ i, Blocks F (D i)} {s : Fin (C.flatten D).length → ℂ}
    {A T : ∀ i, (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hA : ∀ i, ∀ k ∈ unitaryCompact F (C.size i),
      ∀ u ∈ inducedKFinite (π i) (fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - t i),
        A i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k u) =
          Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k (A i u))
    (hT : ∀ i, ∀ k ∈ unitaryCompact F (C.size i), ∀ v ∈ (J i).KFinite,
      T i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k v) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k (T i v))
    (hTA : ∀ i, ∀ v ∈ (J i).KFinite,
      ∃ u ∈ inducedKFinite (π i) (fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - t i), A i u = T i v)
    (hTs : ∀ i, ∀ v ∈ (J i).KFinite, Continuous (T i v))
    {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ inducedKFinite J t) :
    ∃ f ∈ inducedKFinite (flattenBlocks D π) s,
      stageMap C t (tensorMap A) f = stageMap C t (tensorMap T) h := by
  classical
  have hVK : ∀ k ∈ unitaryCompact F N, ∀ v ∈ inducedSpace J t,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k v ∈ inducedSpace J t :=
    fun k _ v hv => rightTranslation_mem_inducedSpace hv k
  -- the slices of `h` at unitary points
  have hWfin : FiniteDimensional ℂ (translatesSpan h) := (mem_kFiniteVectors_iff _ _ _).mp hh.2
  let Y : Submodule ℂ (C.Levi F → ℂ) := (translatesSpan h).map (sliceMap C t 1)
  have hslice : ∀ κ ∈ unitaryCompact F N, slice C t h κ ∈ Y := by
    intro κ hκ
    refine ⟨_, Submodule.subset_span ⟨⟨κ, hκ⟩, rfl⟩, ?_⟩
    change slice C t (fun x => h (x * κ)) 1 = _
    rw [← slice_mul_right, one_mul]
  have hYJ : Y ≤ RealLeviProducts.prodSpan fun i => (J i).KFinite := by
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have h1 := slice_mem_kFiniteLeviProduct
      (⟨_, rightTranslation_mem_kFiniteFunctions _ _ hVK hh k.2⟩ : inducedKFinite J t) 1
    rw [kFiniteLeviProduct_eq_productSpan] at h1
    exact h1
  have hYK : ∀ k : C.Levi F, (∀ j, k j ∈ unitaryCompact F (C.size j)) →
      ∀ y ∈ Y, (fun m => y (m * k)) ∈ Y := by
    rintro k hk _ ⟨w, hw, rfl⟩
    refine ⟨_, translatesSpan_stable h (leviEmbedding_mem_unitaryCompact' hk) hw, ?_⟩
    have e1 := slice_mul_right (C := C) t w 1 (C.leviEmbedding F k)
    have e2 := slice_leviEmbedding_mul C t w k hk 1
    change slice C t (fun x => w (x * C.leviEmbedding F k)) 1 = fun m => slice C t w 1 (m * k)
    rw [← e1, one_mul, ← e2, mul_one]
  -- the partial functions of the slices
  let P : ∀ i, Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ) := fun i =>
    Submodule.span ℂ {φ | ∃ y ∈ Y, ∃ m : C.Levi F, φ = fun x => y (Function.update m i x)}
  have hYtop : Y ≤ RealLeviProducts.prodSpan fun j =>
      (⊤ : Submodule ℂ (Langlands.GeneralLinear (C.size j) F → ℂ)) :=
    hYJ.trans (prodSpan_mono fun _ => le_top)
  have hPfin : ∀ i, FiniteDimensional ℂ (P i) := by
    intro i
    obtain ⟨Yi, hYi, hpart⟩ := exists_finiteDimensional_partialSpan i Y hYtop
    refine Submodule.finiteDimensional_of_le (S₂ := Yi) (Submodule.span_le.mpr ?_)
    rintro _ ⟨y, hy, m, rfl⟩
    exact hpart y hy m
  have hPJ : ∀ i, P i ≤ (J i).KFinite := by
    intro i
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, m, rfl⟩
    obtain ⟨V, -, hVW, hle⟩ := partialSpan_of_mem_prodSpan (hYJ hy) i
    exact hVW (hle (partial_mem_partialSpan y i m))
  have hPK : ∀ i, ∀ k ∈ unitaryCompact F (C.size i), ∀ v ∈ P i,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k v ∈ P i := by
    intro i k hk
    have hle : P i ≤ (P i).comap
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, hy, m, rfl⟩
      refine Submodule.subset_span ⟨fun m' => y (m' * Pi.mulSingle i k),
        hYK _ (mulSingle_mem_of_mem (fun j => unitaryCompact F (C.size j)) i hk) y hy, m, ?_⟩
      funext x
      change y (Function.update m i (x * k)) = y (Function.update m i x * Pi.mulSingle i k)
      rw [update_mul_mulSingle]
    exact fun v hv => hle hv
  have hYP : ∀ y ∈ Y, y ∈ RealLeviProducts.prodSpan P := fun y hy =>
    RealLeviProducts.mem_prodSpan P y fun m i => Submodule.subset_span ⟨y, hy, m, rfl⟩
  -- the sections
  have hsec : ∀ i, ∃ σ : (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ), ∀ v ∈ P i,
        σ v ∈ inducedKFinite (π i) (fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - t i) ∧
        A i (σ v) = T i v ∧ ∀ k ∈ unitaryCompact F (C.size i),
          σ (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k v) =
            Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k (σ v) :=
    fun i => exists_block_section
      (Z := inducedKFinite (π i) (fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - t i)) (V := P i)
      (fun u hu => hu.1.1.continuous)
      (fun k hk u hu => rightTranslation_mem_kFiniteFunctions _ _
        (fun k _ v hv => rightTranslation_mem_inducedSpace hv k) hu hk)
      (fun u hu => hu.2) (hPK i) (hA i) (fun k hk v hv => hT i k hk v (hPJ i hv))
      (fun v hv => hTA i v (hPJ i hv)) (fun v hv => hTs i v (hPJ i hv))
  choose σ hσ using hsec
  have heq : IsSliceEquivariant C t (tensorMap σ) h :=
    isSliceEquivariant_tensorMap (Z := P) (fun i v hv k hk => (hσ i v hv).2.2 k hk)
      fun κ hκ => hYP _ (hslice κ hκ)
  have hσs : ∀ i, ∀ v ∈ P i,
      ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ (σ i v) :=
    fun i v hv => (hσ i v hv).1.1.1
  refine ⟨stageMap C t (tensorMap σ) h, IsSliceClass.mem_inducedKFinite
    { smooth := contMDiff_stageMap heq hh.1.1 Y hslice fun w hw =>
        (isLeviSmooth_inducingCharacter (F := F) C t).mul (isLeviSmooth_tensorMap hσs (hYP w hw))
      kFinite := stageMap_mem_kFiniteVectors heq hh.2
      unipotent := fun u hu g => stageMap_unipotent_coarse heq hu g
      slice_mem := fun κ hκ => by
        rw [slice_stageMap_of_compact heq hκ]
        exact tensorMap_mem_prodSpan (fun i v hv => (hσ i v hv).1.1) (hYP _ (hslice κ hκ)) },
    ?_⟩
  rw [stageMap_comp heq]
  refine stageMap_congr fun κ hκ => ?_
  rw [LinearMap.comp_apply, tensorMap_comp _ _ (hYP _ (hslice κ hκ))]
  exact tensorMap_congr (fun i v hv => (hσ i v hv).2.1) (hYP _ (hslice κ hκ))

end Langlands.NormalizedIntertwining.Archimedean.Stages
