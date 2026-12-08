import Langlands.Representation.NormalizedIntertwining.Archimedean.StageMembership
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite

/-!
# Slices of functions induced from a refinement

For a block shape `C`, a refinement `D` of `C` and blocks `π i` of the refinements `D i`, the
slices along `C` of a `K`-finite function of the induced space of the flattened shape
`C.flatten D` lie in the span of products of `K`-finite functions of the block inductions
`I_{D_i}(π_i, s|_i - z_i)`. Together with the module `StageMembership` this shows that the
induced map `stageMap C z (⊗_i T_i)` carries `K`-finite functions of `I_{C.flatten D}(π, s)` to
`K`-finite functions of `I_{C.flatten D'}(ρ, s')`. See the paired Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Geometric (BlockRefinement)

variable {F : Type} [RCLike F] {N : ℕ} {C : BlockShape N}

/-! ### Updates of tuples -/

theorem update_mul_mulSingle {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ j, Group (G j)]
    (m : ∀ j, G j) (i : ι) (x y : G i) :
    Function.update m i (x * y) = Function.update m i x * Pi.mulSingle i y := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]

theorem update_mul_left {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ j, Group (G j)]
    (m : ∀ j, G j) (i : ι) (x y : G i) :
    Function.update m i (x * y) = Pi.mulSingle i x * Function.update m i y := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]

theorem update_eq_mul_mulSingle {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ j, Group (G j)] (m : ∀ j, G j) (i : ι) (x : G i) :
    Function.update m i x = Function.update m i 1 * Pi.mulSingle i x := by
  rw [← update_mul_mulSingle, one_mul]

theorem update_mem_of_mem {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ j, Group (G j)]
    (S : ∀ j, Subgroup (G j)) {K : ∀ j, G j} (hK : ∀ j, K j ∈ S j) (i : ι) {x : G i}
    (hx : x ∈ S i) (j : ι) : Function.update K i x j ∈ S j := by
  by_cases h : j = i
  · subst h
    rw [Function.update_self]
    exact hx
  · rw [Function.update_of_ne h]
    exact hK j

theorem mulSingle_mem_of_mem {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ j, Group (G j)]
    (S : ∀ j, Subgroup (G j)) (i : ι) {x : G i} (hx : x ∈ S i) (j : ι) :
    Pi.mulSingle i x j ∈ S j :=
  update_mem_of_mem S (K := 1) (fun j => one_mem (S j)) i hx j

theorem prod_mulSingle_eq {c : ℕ} {α : Fin c → Type} [∀ j, One (α j)] (v : ∀ j, α j → ℂ)
    (hv : ∀ j, v j 1 = 1) (i : Fin c) (x : α i) :
    ∏ j, v j (Pi.mulSingle i x j) = v i x := by
  rw [show Pi.mulSingle i x = Function.update (1 : ∀ j, α j) i x from rfl,
    StageTensor.prod_update_apply]
  simp only [Pi.one_apply, hv, Finset.prod_const_one, mul_one]

/-! ### Unitary and unipotent Levi elements -/

theorem leviEmbedding_mem_unitaryCompact' {k : C.Levi F}
    (hk : ∀ j, k j ∈ unitaryCompact F (C.size j)) :
    C.leviEmbedding F k ∈ unitaryCompact F N :=
  LeviTensor.leviEmbedding_mem_unitaryCompact_of_mem (q := k) fun j _ => hk j

/-- Levi elements whose blocks lie in the unipotent radicals of the refinement lie in the
flattened unipotent radical. -/
theorem leviEmbedding_mem_flatten_unipotent {D : BlockRefinement C} (U : C.Levi F)
    (hU : ∀ j, U j ∈ (D j).unipotentSubgroup F) :
    C.leviEmbedding F U ∈ (C.flatten D).unipotentSubgroup F := by
  have hp : C.leviEmbedding F U ∈ C.parabolic F := by
    rw [← C.leviInParabolic_val F U]
    exact (C.leviInParabolic F U).2
  rw [mem_flatten_unipotentSubgroup_iff]
  refine ⟨hp, fun j => ?_⟩
  have e : (⟨C.leviEmbedding F U, hp⟩ : C.parabolic F) = C.leviInParabolic F U :=
    Subtype.ext (C.leviInParabolic_val F U).symm
  rw [e, BlockShape.leviProjection_section]
  exact hU j

/-- The unipotent radical of `C` lies in the flattened unipotent radical. -/
theorem unipotentSubgroup_le_flatten (D : BlockRefinement C) {u : Langlands.GeneralLinear N F}
    (hu : u ∈ C.unipotentSubgroup F) : u ∈ (C.flatten D).unipotentSubgroup F := by
  obtain ⟨p, hp, rfl⟩ := hu
  rw [mem_flatten_unipotentSubgroup_iff]
  refine ⟨p.2, fun j => ?_⟩
  have h1 : C.leviProjection F p = 1 := hp
  show C.leviProjection F p j ∈ _
  rw [h1]
  exact one_mem _

/-! ### Coarse Levi elements of the flattened Levi -/

theorem coarseLevi_symm (D : BlockRefinement C) (L : ∀ j, (D j).Levi F) (j : Fin C.length) :
    coarseLevi D ((Geometric.flattenedLeviProductEquiv F C D).symm L) j =
      (D j).leviEmbedding F (L j) := by
  rw [coarseLevi_apply, MulEquiv.apply_symm_apply]

theorem coarseLevi_symm_mulSingle (D : BlockRefinement C) (i : Fin C.length)
    (l : (D i).Levi F) :
    coarseLevi D ((Geometric.flattenedLeviProductEquiv F C D).symm (Pi.mulSingle i l)) =
      Pi.mulSingle i ((D i).leviEmbedding F l) := by
  funext j
  rw [coarseLevi_symm]
  by_cases h : j = i
  · subst h
    simp only [Pi.mulSingle_eq_same]
  · simp only [Pi.mulSingle_eq_of_ne h, map_one]

/-- The slice along `C` at a coarse element of the flattened Levi in terms of the flattened
slice. -/
theorem slice_coarseLevi {D : BlockRefinement C} (s : Fin (C.flatten D).length → ℂ)
    (z : Fin C.length → ℂ) (h : Langlands.GeneralLinear N F → ℂ)
    (g : Langlands.GeneralLinear N F) (x : (C.flatten D).Levi F) :
    slice C z h g (coarseLevi D x) =
      (∏ j, inducingCharacter (D j) (fun a => s (C.flattenBlockEquiv D ⟨j, a⟩) - z j)
        (Geometric.flattenedLeviProductEquiv F C D x j)) *
        slice (C.flatten D) s h g x := by
  have hP : (∏ j, inducingCharacter (D j) (fun a => s (C.flattenBlockEquiv D ⟨j, a⟩) - z j)
      (Geometric.flattenedLeviProductEquiv F C D x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => inducingCharacter_ne_zero _ _
  simp only [slice]
  rw [leviEmbedding_coarseLevi, inducingCharacter_flatten (D := D) s z x, mul_inv]
  rw [show ∀ a b c d : ℂ, a * (b * c * d) = b * d * (a * c) from fun a b c d => by ring,
    mul_inv_cancel₀ hP, mul_one]

/-! ### Products along the flattened Levi -/

open StageTensor in
/-- An element of the tensor product of the flattened blocks, read on the product of the Levi
subgroups of the refinements, lies in the span of products of elements of the tensor products
of the blocks of each refinement. -/
theorem comp_symm_mem_prodSpan {D : BlockRefinement C} {π : ∀ i, Blocks F (D i)}
    {ψ : (C.flatten D).Levi F → ℂ} (hψ : ψ ∈ leviProduct (flattenBlocks D π)) :
    (fun L => ψ ((Geometric.flattenedLeviProductEquiv F C D).symm L)) ∈
      RealLeviProducts.prodSpan fun j => leviProduct (π j) := by
  let Φ : ((C.flatten D).Levi F → ℂ) →ₗ[ℂ] ((∀ j, (D j).Levi F) → ℂ) :=
    LinearMap.funLeft ℂ ℂ (Geometric.flattenedLeviProductEquiv F C D).symm
  suffices h : leviProduct (flattenBlocks D π) ≤
      (RealLeviProducts.prodSpan fun j => leviProduct (π j)).comap Φ from h hψ
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  let T : ((j : Fin C.length) × Fin (D j).length) → Type := fun p => (π p.1 p.2).space
  let v' := (Equiv.piCongrLeft' T (C.flattenBlockEquiv D)).symm v
  have hv' : ∀ q, v' ((C.flattenBlockEquiv D).symm q) = v q := fun q =>
    Equiv.piCongrLeft'_symm_apply_apply T (C.flattenBlockEquiv D) v q
  have e : (fun L : ∀ j, (D j).Levi F => ∏ q, (v q : Langlands.GeneralLinear
      ((C.flatten D).size q) F → ℂ) ((Geometric.flattenedLeviProductEquiv F C D).symm L q)) =
      fun L => ∏ j, (fun l : (D j).Levi F => ∏ a,
        (v' ⟨j, a⟩ : Langlands.GeneralLinear ((D j).size a) F → ℂ) (l a)) (L j) := by
    funext L
    rw [Fintype.prod_equiv (C.flattenBlockEquiv D).symm _
      (fun p => (v' p : Langlands.GeneralLinear ((D p.1).size p.2) F → ℂ) (L p.1 p.2))
      (fun q => by rw [hv' q]; rfl), Fintype.prod_sigma]
  change (fun L => ∏ q, (v q : Langlands.GeneralLinear ((C.flatten D).size q) F → ℂ)
    ((Geometric.flattenedLeviProductEquiv F C D).symm L q)) ∈
      RealLeviProducts.prodSpan fun j => leviProduct (π j)
  rw [e]
  refine prod_mem_prodSpan (W := fun j => leviProduct (π j))
    (v := fun j (l : (D j).Levi F) => ∏ a,
      (v' ⟨j, a⟩ : Langlands.GeneralLinear ((D j).size a) F → ℂ) (l a)) fun j => ?_
  unfold leviProduct
  exact Submodule.subset_span ⟨fun a => v' ⟨j, a⟩, rfl⟩

open StageTensor in
/-- Restricting an element of the tensor product of the flattened blocks to the Levi subgroup
of one refinement gives an element of the tensor product of its blocks. -/
theorem mulSingle_mem_leviProduct {D : BlockRefinement C} {π : ∀ i, Blocks F (D i)}
    {ψ : (C.flatten D).Levi F → ℂ} (hψ : ψ ∈ leviProduct (flattenBlocks D π)) (i : Fin C.length) :
    (fun l : (D i).Levi F =>
      ψ ((Geometric.flattenedLeviProductEquiv F C D).symm (Pi.mulSingle i l))) ∈
        leviProduct (π i) := by
  obtain ⟨V, -, hVW, hle⟩ := partialSpan_of_mem_prodSpan (comp_symm_mem_prodSpan hψ) i
  exact hVW (hle (partial_mem_partialSpan _ i 1))

open StageTensor in
/-- Multiplying an element of a span of products by a product function. -/
theorem prod_mul_mem_prodSpan_top {c : ℕ} {α : Fin c → Type} {W : ∀ j, Submodule ℂ (α j → ℂ)}
    (u : ∀ j, α j → ℂ) {φ : (∀ j, α j) → ℂ} (hφ : φ ∈ RealLeviProducts.prodSpan W) :
    (fun L => (∏ j, u j (L j)) * φ L) ∈
      RealLeviProducts.prodSpan fun j => (⊤ : Submodule ℂ (α j → ℂ)) := by
  induction hφ using prodSpan_induction with
  | hprod v hv =>
    have e : (fun L : ∀ j, α j => (∏ j, u j (L j)) * ∏ j, v j (L j)) =
        fun L => ∏ j, (u j * v j) (L j) := by
      funext L
      rw [← Finset.prod_mul_distrib]
      rfl
    rw [e]
    exact prod_mem_prodSpan fun j => Submodule.mem_top
  | hzero =>
    convert (RealLeviProducts.prodSpan fun j => (⊤ : Submodule ℂ (α j → ℂ))).zero_mem using 1
    funext L
    simp
  | hadd φ ψ _ _ h₁ h₂ =>
    convert (RealLeviProducts.prodSpan fun j => (⊤ : Submodule ℂ (α j → ℂ))).add_mem h₁ h₂
      using 1
    funext L
    simp [mul_add]
  | hsmul a φ _ h₁ =>
    convert (RealLeviProducts.prodSpan fun j => (⊤ : Submodule ℂ (α j → ℂ))).smul_mem a h₁
      using 1
    funext L
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-! ### Partial slices: smoothness and derivatives -/

theorem contMDiff_slicePartial (z : Fin C.length → ℂ) (i : Fin C.length) (m : C.Levi F)
    {h : Langlands.GeneralLinear N F → ℂ} (hh : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h) :
    ContMDiff (matrixModel F (C.size i)) 𝓘(ℝ, ℂ) ∞ (slicePartial (B := C) z 1 i m h) := by
  have e : (slicePartial (B := C) z 1 i m h : Langlands.GeneralLinear (C.size i) F → ℂ) =
      fun x => (inducingCharacter C z (Function.update m i 1))⁻¹ *
        LeviTensor.blockRestriction (B := C) z i
          (fun y => h (C.leviEmbedding F (Function.update m i 1) * y)) x := by
    funext x
    simp only [slicePartial, LinearMap.coe_mk, AddHom.coe_mk,
      LeviTensor.blockRestriction_apply, slice, mul_one]
    rw [update_eq_mul_mulSingle m i x, inducingCharacter_mul, map_mul, mul_inv, mul_assoc]
  rw [e]
  exact LeviTensor.contMDiff_mul_fun contMDiff_const
    (LeviTensor.contMDiff_blockRestriction z i (hh.comp contMDiff_mul_left))

variable (C) in
/-- The direction in `𝔤𝔩_N(F)` of a direction `Y` of the block `i`: the derivative at `1` of the
block inclusion `X ↦ ι_i(X)` applied to `Y`. -/
noncomputable def blockDirection (i : Fin C.length)
    (Y : Matrix (Fin (C.size i)) (Fin (C.size i)) F) : Matrix (Fin N) (Fin N) F :=
  fderiv ℝ (LeviTensor.blockInclusionMatrix (B := C) i) 1 Y

theorem hasDerivAt_blockSingle_expCurve (i : Fin C.length)
    (Y : Matrix (Fin (C.size i)) (Fin (C.size i)) F) :
    HasDerivAt (fun t => (C.leviEmbedding F (LeviTensor.blockSingle i (LeviTensor.expCurve F Y t)) :
      Matrix (Fin N) (Fin N) F)) (blockDirection C i Y) 0 := by
  have hd : HasFDerivAt (LeviTensor.blockInclusionMatrix (B := C) i)
      (fderiv ℝ (LeviTensor.blockInclusionMatrix (B := C) i) 1) 1 :=
    ((LeviTensor.contDiff_blockInclusionMatrix (F := F) i).differentiable
      (by simp)).differentiableAt.hasFDerivAt
  have h := hd.comp_hasDerivAt_of_eq (0 : ℝ) (LeviTensor.hasDerivAt_expCurve Y)
    (by simp [LeviTensor.expCurve_zero])
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact (LeviTensor.blockInclusionMatrix_val i _).symm

/-- **The right derivative of a partial slice.** For a direction `Y` of the block `i`,
`R(Y)` of the partial slice of `h` is the partial slice of `R(ι_i Y) h` minus the derivative of
the block character times the partial slice of `h`. -/
theorem rightDerivative_slicePartial (z : Fin C.length → ℂ) (i : Fin C.length) (m : C.Levi F)
    {h : Langlands.GeneralLinear N F → ℂ} (hh : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h)
    (Y : Matrix (Fin (C.size i)) (Fin (C.size i)) F) :
    rightDerivative (matrixModel F (C.size i)) Y (slicePartial (B := C) z 1 i m h) =
      slicePartial (B := C) z 1 i m
          (rightDerivative (matrixModel F N) (blockDirection C i Y) h) -
        rightDerivative (matrixModel F (C.size i)) Y
          (LeviTensor.detCharacter F (C.size i) (z i + (blockHalfExponent C.size i : ℂ))) 1 •
          slicePartial (B := C) z 1 i m h := by
  funext x
  have hχs := LeviTensor.contMDiff_detCharacter (F := F) (C.size i)
    (z i + (blockHalfExponent C.size i : ℂ))
  have hχ : HasDerivAt (fun t => LeviTensor.detCharacter F (C.size i)
      (z i + (blockHalfExponent C.size i : ℂ)) (LeviTensor.expCurve F Y t))
      (rightDerivative (matrixModel F (C.size i)) Y
        (LeviTensor.detCharacter F (C.size i) (z i + (blockHalfExponent C.size i : ℂ))) 1) 0 := by
    simpa only [one_mul] using LeviTensor.hasDerivAt_mul_expCurve hχs 1 Y
  have hχ0 : LeviTensor.detCharacter F (C.size i) (z i + (blockHalfExponent C.size i : ℂ))
      (LeviTensor.expCurve F Y 0) = 1 := by
    rw [LeviTensor.expCurve_zero]
    exact LeviTensor.detCharacter_eq_one _ (one_mem _)
  have hinv := hχ.fun_inv (by rw [hχ0]; exact one_ne_zero)
  have hγ0 : C.leviEmbedding F (LeviTensor.blockSingle i (LeviTensor.expCurve F Y 0)) = 1 := by
    rw [LeviTensor.expCurve_zero]
    simp
  have hH := LeviTensor.hasDerivAt_mul_curve hh (C.leviEmbedding F (Function.update m i x))
    (hasDerivAt_blockSingle_expCurve i Y) hγ0
  have h2 := (hinv.fun_mul hH).const_mul (inducingCharacter C z (Function.update m i x))⁻¹
  have h1 := LeviTensor.hasDerivAt_mul_expCurve (contMDiff_slicePartial z i m hh) x Y
  have e : (fun t => slicePartial (B := C) z 1 i m h (x * LeviTensor.expCurve F Y t)) =
      fun t => (inducingCharacter C z (Function.update m i x))⁻¹ *
        ((LeviTensor.detCharacter F (C.size i) (z i + (blockHalfExponent C.size i : ℂ))
          (LeviTensor.expCurve F Y t))⁻¹ *
          h (C.leviEmbedding F (Function.update m i x) *
            C.leviEmbedding F (LeviTensor.blockSingle i (LeviTensor.expCurve F Y t)))) := by
    funext t
    simp only [slicePartial, LinearMap.coe_mk, AddHom.coe_mk, slice, mul_one]
    rw [update_mul_mulSingle, inducingCharacter_mul, map_mul, mul_inv,
      LeviTensor.inducingCharacter_blockSingle, mul_assoc]
  rw [e] at h1
  rw [h1.unique h2]
  simp only [hχ0, hγ0, mul_one, one_pow, div_one, inv_one, one_mul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, slicePartial, LinearMap.coe_mk, AddHom.coe_mk, slice]
  ring

/-! ### Partial slices of induced functions -/

section Flatten

variable {D : BlockRefinement C} {π : ∀ i, Blocks F (D i)} {s : Fin (C.flatten D).length → ℂ}

/-- Partial slices along `C` of covariant functions of the flattened shape are covariant for
the refinement. -/
theorem slicePartial_mem_covariant (z : Fin C.length → ℂ) (i : Fin C.length) (m : C.Levi F)
    {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ covariantFunctions (flattenBlocks D π) s) :
    slicePartial (B := C) z 1 i m h ∈
      covariantFunctions (π i) fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i := by
  refine ⟨fun u hu y => ?_, fun g => ?_⟩
  · have hmem : ∀ j, Pi.mulSingle (M := fun j => Langlands.GeneralLinear (C.size j) F) i u j ∈
        (D j).unipotentSubgroup F :=
      mulSingle_mem_of_mem (fun j => (D j).unipotentSubgroup F) i hu
    simp only [slicePartial, LinearMap.coe_mk, AddHom.coe_mk, slice, mul_one]
    rw [update_mul_left, inducingCharacter_mul, inducingCharacter_of_unipotent C (D := D) z _ hmem,
      one_mul, map_mul, hh.1 _ (leviEmbedding_mem_flatten_unipotent _ hmem)]
  · have hψ : slice (C.flatten D) s h (C.leviEmbedding F (Function.update m i g) * 1) ∈
        leviProduct (flattenBlocks D π) := hh.2 _
    have key : slice (D i) (fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i)
        (slicePartial (B := C) z 1 i m h) g =
        (inducingCharacter C z (Function.update m i g))⁻¹ • fun l =>
          slice (C.flatten D) s h (C.leviEmbedding F (Function.update m i g) * 1)
            ((Geometric.flattenedLeviProductEquiv F C D).symm (Pi.mulSingle i l)) := by
      funext l
      have hχ := inducingCharacter_flatten (D := D) s z
        ((Geometric.flattenedLeviProductEquiv F C D).symm (Pi.mulSingle i l))
      rw [MulEquiv.apply_symm_apply,
        prod_mulSingle_eq _ (fun j => inducingCharacter_one (C := D j) _)] at hχ
      simp only [slice, slicePartial, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
        smul_eq_mul, mul_one]
      rw [update_mul_left, inducingCharacter_mul, map_mul,
        ← coarseLevi_symm_mulSingle D i l, leviEmbedding_coarseLevi, hχ, mul_inv, mul_inv]
      ring
    rw [key]
    exact (leviProduct _).smul_mem _ (mulSingle_mem_leviProduct hψ i)

/-- **Partial slices of induced functions are induced.** For `h` in the induced space of the
flattened shape, the partial slice of `h` along `C` in the block `i` lies in the induced
space of the refinement `D i` with parameter `s|_i - z_i`. -/
theorem slicePartial_mem_inducedSpace (z : Fin C.length → ℂ) (i : Fin C.length) (m : C.Levi F)
    {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ inducedSpace (flattenBlocks D π) s) :
    slicePartial (B := C) z 1 i m h ∈
      inducedSpace (π i) fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i := by
  have hit : ∀ Xs, ∀ h ∈ inducedSpace (flattenBlocks D π) s,
      iteratedRightDerivative F Xs (slicePartial (B := C) z 1 i m h) ∈
        (inducedSpace (flattenBlocks D π) s).map (slicePartial (B := C) z 1 i m) := by
    intro Xs
    induction Xs with
    | nil => exact fun h hh => ⟨h, hh, rfl⟩
    | cons X Xs ih =>
      intro h hh
      obtain ⟨h', hh', e⟩ := ih h hh
      change rightDerivative (matrixModel F (C.size i)) X
        (iteratedRightDerivative F Xs (slicePartial (B := C) z 1 i m h)) ∈ _
      rw [← e, rightDerivative_slicePartial z i m hh'.1 X]
      refine ⟨_, (inducedSpace (flattenBlocks D π) s).sub_mem
        (rightDerivative_mem_inducedSpace hh' (blockDirection C i X))
        ((inducedSpace (flattenBlocks D π) s).smul_mem (rightDerivative (matrixModel F (C.size i)) X
          (LeviTensor.detCharacter F (C.size i) (z i + (blockHalfExponent C.size i : ℂ))) 1) hh'),
        ?_⟩
      rw [map_sub, map_smul]
  refine ⟨contMDiff_slicePartial z i m hh.1, fun Xs => ?_⟩
  obtain ⟨h', hh', e⟩ := hit Xs h hh
  rw [← e]
  exact slicePartial_mem_covariant z i m (hh'.2 [])

end Flatten

/-! ### Finiteness of partial functions -/

open StageTensor in
/-- The partial functions in the variable `i` of all elements of a finite-dimensional space of
sums of products lie in one finite-dimensional space. -/
theorem exists_finiteDimensional_partialSpan {c : ℕ} {α : Fin c → Type} (i : Fin c)
    (Y : Submodule ℂ ((∀ j, α j) → ℂ)) [FiniteDimensional ℂ Y]
    (hY : Y ≤ RealLeviProducts.prodSpan fun j => (⊤ : Submodule ℂ (α j → ℂ))) :
    ∃ Yi : Submodule ℂ (α i → ℂ), FiniteDimensional ℂ Yi ∧
      ∀ y ∈ Y, ∀ L : ∀ j, α j, (fun t => y (Function.update L i t)) ∈ Yi := by
  classical
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional Y).mpr inferInstance
  have hfin : ∀ y : S, FiniteDimensional ℂ (partialSpan (y : (∀ j, α j) → ℂ) i) := by
    intro y
    have hy : (y : (∀ j, α j) → ℂ) ∈ Y := hS ▸ Submodule.subset_span (Finset.mem_coe.mpr y.2)
    obtain ⟨V, hV, -, hle⟩ := partialSpan_of_mem_prodSpan (hY hy) i
    exact Submodule.finiteDimensional_of_le hle
  refine ⟨⨆ y : S, partialSpan (y : (∀ j, α j) → ℂ) i, Submodule.finiteDimensional_iSup _,
    fun y hy L => ?_⟩
  rw [← hS] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    exact (le_iSup (fun y : S => partialSpan (y : (∀ j, α j) → ℂ) i) ⟨y, hy⟩)
      (partial_mem_partialSpan y i L)
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a b _ hb => exact Submodule.smul_mem _ a hb

/-- The values of a bilinear map on finite-dimensional spaces lie in one finite-dimensional
space. -/
theorem exists_finiteDimensional_bilinear {P Q : Type*} [AddCommMonoid P] [Module ℂ P]
    [Module.Finite ℂ P] [AddCommMonoid Q] [Module ℂ Q] [Module.Finite ℂ Q] {X : Type*}
    (Γ : P →ₗ[ℂ] Q →ₗ[ℂ] (X → ℂ)) :
    ∃ A : Submodule ℂ (X → ℂ), FiniteDimensional ℂ A ∧ ∀ p q, Γ p q ∈ A :=
  ⟨LinearMap.range (TensorProduct.lift Γ), inferInstance,
    fun p q => ⟨p ⊗ₜ q, TensorProduct.lift.tmul p q⟩⟩

/-- **Finiteness of partial functions along a family of operators.** Let `Λ` be a linear map
from a finite-dimensional space `W` to functions on `∏_j α_j` whose values are sums of
products, `ρ_x` operators on `W` and `ℓ(x) ∈ α_i`, for `x` in a set `X`. Then the functions
`x ↦ Λ(ρ_x w)(L with L_i = ℓ(x))`, for all `w ∈ W` and all `L`, lie in one finite-dimensional
space. -/
theorem exists_finiteDimensional_partials {c : ℕ} {α : Fin c → Type} (i : Fin c)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (Λ : W →ₗ[ℂ] ((∀ j, α j) → ℂ))
    (hΛ : ∀ w, Λ w ∈ RealLeviProducts.prodSpan fun j => (⊤ : Submodule ℂ (α j → ℂ)))
    {X : Type*} (ρ : X → W →ₗ[ℂ] W) (ℓ : X → α i) :
    ∃ A : Submodule ℂ (X → ℂ), FiniteDimensional ℂ A ∧
      ∀ w (L : ∀ j, α j), (fun x => Λ (ρ x w) (Function.update L i (ℓ x))) ∈ A := by
  have hY : LinearMap.range Λ ≤ RealLeviProducts.prodSpan fun j => (⊤ : Submodule ℂ (α j → ℂ)) := by
    rintro _ ⟨w, rfl⟩
    exact hΛ w
  obtain ⟨Yi, hYi, hpart⟩ := exists_finiteDimensional_partialSpan i (LinearMap.range Λ) hY
  let P : (∀ j, α j) → (LinearMap.range Λ →ₗ[ℂ] Yi) := fun L =>
    ((LinearMap.funLeft ℂ ℂ (Function.update L i)).comp (LinearMap.range Λ).subtype).codRestrict
      Yi fun y => hpart y.1 y.2 L
  let Γ : (LinearMap.range Λ →ₗ[ℂ] Yi) →ₗ[ℂ] W →ₗ[ℂ] (X → ℂ) :=
    LinearMap.mk₂ ℂ (fun Q w x => (Q (Λ.rangeRestrict (ρ x w)) : α i → ℂ) (ℓ x))
      (fun Q₁ Q₂ w => rfl)
      (fun a Q w => rfl)
      (fun Q w₁ w₂ => by
        funext x
        simp only [map_add, Submodule.coe_add, Pi.add_apply])
      (fun a Q w => by
        funext x
        simp only [map_smul, Submodule.coe_smul, Pi.smul_apply])
  have hHom : FiniteDimensional ℂ (LinearMap.range Λ →ₗ[ℂ] Yi) := LinearMap.finiteDimensional
  obtain ⟨A, hA, hΓ⟩ := exists_finiteDimensional_bilinear Γ
  exact ⟨A, hA, fun w L => hΓ (P L) w⟩

/-! ### Blockwise factorizations of Levi elements -/

/-- The unitary factors of chosen factorizations `M_j = p_j k_j` of the blocks of `M`, with
`p_j` in the upper block parabolic of the refinement `D j` and `k_j` unitary. -/
noncomputable def refinedCompactPart (D : BlockRefinement C) (M : C.Levi F) : C.Levi F :=
  fun j => (iwasawaCompact (D j) (M j) : Langlands.GeneralLinear (C.size j) F)

/-- The Levi components, in the Levi subgroups of the refinements, of the parabolic factors
of the factorizations `M_j = p_j k_j`. -/
noncomputable def refinedLeviPart (D : BlockRefinement C) (M : C.Levi F) : ∀ j, (D j).Levi F :=
  fun j => (D j).leviProjection F (iwasawaParabolic (D j) (M j))

theorem refinedCompactPart_mem (D : BlockRefinement C) (M : C.Levi F) (j : Fin C.length) :
    refinedCompactPart D M j ∈ unitaryCompact F (C.size j) :=
  (iwasawaCompact (D j) (M j)).2

theorem refinedCompactPart_update (D : BlockRefinement C) (m : C.Levi F) (i : Fin C.length)
    (x : Langlands.GeneralLinear (C.size i) F) :
    refinedCompactPart D (Function.update m i x) = Function.update (refinedCompactPart D m) i
      (iwasawaCompact (D i) x : Langlands.GeneralLinear (C.size i) F) := by
  funext j
  exact Function.apply_update (fun j (y : Langlands.GeneralLinear (C.size j) F) =>
    (iwasawaCompact (D j) y : Langlands.GeneralLinear (C.size j) F)) m i x j

theorem refinedLeviPart_update (D : BlockRefinement C) (m : C.Levi F) (i : Fin C.length)
    (x : Langlands.GeneralLinear (C.size i) F) :
    refinedLeviPart D (Function.update m i x) = Function.update (refinedLeviPart D m) i
      ((D i).leviProjection F (iwasawaParabolic (D i) x)) := by
  funext j
  exact Function.apply_update (fun j (y : Langlands.GeneralLinear (C.size j) F) =>
    (D j).leviProjection F (iwasawaParabolic (D j) y)) m i x j

/-- **The slice at a Levi element through the refinement.** For `h` left invariant under the
flattened unipotent radical, the slice along `C` at `M` is the slice of the right translate of
`h` by the unitary factors of `M`, taken at the Levi components of the parabolic factors. -/
theorem slice_one_eq_refined {D : BlockRefinement C} (z : Fin C.length → ℂ)
    {h : Langlands.GeneralLinear N F → ℂ}
    (hU : ∀ u ∈ (C.flatten D).unipotentSubgroup F, ∀ g, h (u * g) = h g) (M : C.Levi F) :
    slice C z h 1 M =
      slice C z (fun y => h (y * C.leviEmbedding F (refinedCompactPart D M))) 1
        (coarseLevi D ((Geometric.flattenedLeviProductEquiv F C D).symm
          (refinedLeviPart D M))) := by
  let U : C.Levi F := fun j => ((D j).unipotentPart F (iwasawaParabolic (D j) (M j))).1.val
  have hUmem : ∀ j, U j ∈ (D j).unipotentSubgroup F := fun j =>
    ⟨((D j).unipotentPart F (iwasawaParabolic (D j) (M j))).1,
      ((D j).unipotentPart F (iwasawaParabolic (D j) (M j))).2, rfl⟩
  have hM : M = U * coarseLevi D ((Geometric.flattenedLeviProductEquiv F C D).symm
      (refinedLeviPart D M)) * refinedCompactPart D M := by
    funext j
    rw [Pi.mul_apply, Pi.mul_apply, coarseLevi_symm]
    have h2 : (iwasawaParabolic (D j) (M j) : Langlands.GeneralLinear (C.size j) F) =
        U j * (D j).leviEmbedding F (refinedLeviPart D M j) :=
      congrArg Subtype.val (((D j).decomposition F).symm_apply_apply _).symm
    calc M j = (iwasawaParabolic (D j) (M j) : Langlands.GeneralLinear (C.size j) F) *
          refinedCompactPart D M j := iwasawa_eq (D j) (M j)
      _ = _ := by rw [h2]
  have hK : inducingCharacter C z (refinedCompactPart D M) = 1 :=
    inducingCharacter_of_compact C z _ (refinedCompactPart_mem D M)
  have hUχ : inducingCharacter C z U = 1 := inducingCharacter_of_unipotent C (D := D) z U hUmem
  have hUf : C.leviEmbedding F U ∈ (C.flatten D).unipotentSubgroup F :=
    leviEmbedding_mem_flatten_unipotent U hUmem
  conv_lhs => rw [hM]
  simp only [slice, map_mul, inducingCharacter_mul, hK, hUχ, one_mul, mul_one]
  rw [mul_assoc (C.leviEmbedding F U), hU _ hUf]

/-! ### Slices of `K`-finite induced functions of the flattened shape -/

section FlattenSlices

variable {D : BlockRefinement C} {π : ∀ i, Blocks F (D i)} {s : Fin (C.flatten D).length → ℂ}

/-- For a finite-dimensional space `W` of functions of the induced space of the flattened shape,
stable under unitary right translations, the partial slices along `C` in the block `i` of all
functions of `W` lie in one finite-dimensional space. -/
theorem exists_finiteDimensional_slicePartials (z : Fin C.length → ℂ)
    (W : Submodule ℂ (Langlands.GeneralLinear N F → ℂ)) [FiniteDimensional ℂ W]
    (hWV : W ≤ inducedSpace (flattenBlocks D π) s)
    (hWK : ∀ k ∈ unitaryCompact F N, ∀ w ∈ W,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k w ∈ W) (i : Fin C.length) :
    ∃ A : Submodule ℂ (Langlands.GeneralLinear (C.size i) F → ℂ), FiniteDimensional ℂ A ∧
      ∀ w ∈ W, ∀ m : C.Levi F, slicePartial (B := C) z 1 i m w ∈ A := by
  let e := Geometric.flattenedLeviProductEquiv F C D
  let Λ : W →ₗ[ℂ] ((∀ j, (D j).Levi F) → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (fun L => coarseLevi D (e.symm L))) ∘ₗ (sliceMap C z 1) ∘ₗ W.subtype
  have hΛ : ∀ w, Λ w ∈ RealLeviProducts.prodSpan fun j => (⊤ : Submodule ℂ ((D j).Levi F → ℂ)) := by
    intro w
    have hw := hWV w.2
    have hψ : slice (C.flatten D) s (w : Langlands.GeneralLinear N F → ℂ) 1 ∈
        leviProduct (flattenBlocks D π) := (hw.2 []).2 1
    have h1 := prod_mul_mem_prodSpan_top (fun j l => inducingCharacter (D j)
      (fun a => s (C.flattenBlockEquiv D ⟨j, a⟩) - z j) l) (comp_symm_mem_prodSpan hψ)
    convert h1 using 1
    funext L
    change slice C z (w : Langlands.GeneralLinear N F → ℂ) 1 (coarseLevi D (e.symm L)) = _
    rw [slice_coarseLevi s z, MulEquiv.apply_symm_apply]
  have hmulSingle : ∀ x : Langlands.GeneralLinear (C.size i) F,
      C.leviEmbedding F (Pi.mulSingle i (iwasawaCompact (D i) x :
        Langlands.GeneralLinear (C.size i) F)) ∈ unitaryCompact F N := fun x =>
    leviEmbedding_mem_unitaryCompact'
      (mulSingle_mem_of_mem (fun j => unitaryCompact F (C.size j)) i (iwasawaCompact (D i) x).2)
  let ρ : Langlands.GeneralLinear (C.size i) F → W →ₗ[ℂ] W := fun x =>
    (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
      (C.leviEmbedding F (Pi.mulSingle i (iwasawaCompact (D i) x :
        Langlands.GeneralLinear (C.size i) F)))).restrict
      fun w hw => hWK _ (hmulSingle x) w hw
  obtain ⟨A, hA, hmem⟩ := exists_finiteDimensional_partials i Λ hΛ ρ
    fun x => (D i).leviProjection F (iwasawaParabolic (D i) x)
  refine ⟨A, hA, fun w hw m => ?_⟩
  have hK1 : C.leviEmbedding F (Function.update (refinedCompactPart D m) i 1) ∈
      unitaryCompact F N :=
    leviEmbedding_mem_unitaryCompact' (update_mem_of_mem (fun j => unitaryCompact F (C.size j))
      (refinedCompactPart_mem D m) i (one_mem _))
  have hwm := hWK _ hK1 w hw
  have hU : ∀ u ∈ (C.flatten D).unipotentSubgroup F, ∀ g, w (u * g) = w g := ((hWV hw).2 []).1
  convert hmem ⟨_, hwm⟩ (refinedLeviPart D m) using 1
  funext x
  change slice C z w 1 (Function.update m i x) =
    slice C z (fun y => w (y * C.leviEmbedding F (Pi.mulSingle i (iwasawaCompact (D i) x :
      Langlands.GeneralLinear (C.size i) F)) *
        C.leviEmbedding F (Function.update (refinedCompactPart D m) i 1))) 1
      (coarseLevi D (e.symm (Function.update (refinedLeviPart D m) i
        ((D i).leviProjection F (iwasawaParabolic (D i) x)))))
  have hK : refinedCompactPart D (Function.update m i x) =
      Pi.mulSingle i (iwasawaCompact (D i) x : Langlands.GeneralLinear (C.size i) F) *
        Function.update (refinedCompactPart D m) i 1 := by
    rw [refinedCompactPart_update, ← update_mul_left, mul_one]
  rw [slice_one_eq_refined z hU (Function.update m i x), hK, refinedLeviPart_update, map_mul]
  simp only [mul_assoc]
  rfl

/-- **Slices of `K`-finite functions induced from a refinement.** For a `K`-finite function `f`
of the induced space of the flattened shape `C.flatten D` and `κ ∈ K`, the slice of `f` along
`C` at `κ` lies in the span of products of `K`-finite functions of the block inductions
`I_{D_i}(π_i, s|_i - z_i)`. -/
theorem slice_mem_prodSpan_of_flatten (z : Fin C.length → ℂ)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedKFinite (flattenBlocks D π) s)
    {κ : Langlands.GeneralLinear N F} (hκ : κ ∈ unitaryCompact F N) :
    slice C z f κ ∈ RealLeviProducts.prodSpan fun i =>
      inducedKFinite (π i) fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i := by
  have hVK : ∀ k ∈ unitaryCompact F N, ∀ v ∈ inducedSpace (flattenBlocks D π) s,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k v ∈
        inducedSpace (flattenBlocks D π) s := fun k _ v hv => rightTranslation_mem_inducedSpace hv k
  have hκf : slice C z f κ =
      slice C z (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) κ f) 1 := by
    have h := slice_mul_right (C := C) z f 1 κ
    rwa [one_mul] at h
  rw [hκf]
  have hf' := rightTranslation_mem_kFiniteFunctions _ _ hVK hf hκ
  generalize Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) κ f = f' at hf'
  let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F) f')
  have : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp hf'.2
  have hWV : W ≤ inducedSpace (flattenBlocks D π) s := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    exact rightTranslation_mem_inducedSpace hf'.1 _)
  have hWK : ∀ k ∈ unitaryCompact F N, ∀ w ∈ W,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k w ∈ W := by
    intro k hk
    have hle : W ≤ W.comap (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k', rfl⟩
      refine Submodule.subset_span ⟨⟨k * k', mul_mem hk k'.2⟩, ?_⟩
      simp only [map_mul, Module.End.mul_apply]
    exact fun w hw => hle hw
  have hfW : f' ∈ W := by
    have h := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        f') 1)
    simpa using h
  choose A hA hAmem using fun i => exists_finiteDimensional_slicePartials (π := π) z W hWV hWK i
  have h1 : slice C z f' 1 ∈ RealLeviProducts.prodSpan A :=
    RealLeviProducts.mem_prodSpan A _ fun m j => hAmem j f' hfW m
  have hZ : ∀ (m : C.Levi F) j, (fun x => slice C z f' 1 (Function.update m j x)) ∈
      inducedKFinite (π j) fun a => s (C.flattenBlockEquiv D ⟨j, a⟩) - z j := by
    intro m j
    refine ⟨slicePartial_mem_inducedSpace z j m hf'.1, (mem_kFiniteVectors_iff _ _ _).mpr ?_⟩
    refine Submodule.finiteDimensional_of_le (S₂ := A j) (Submodule.span_le.mpr ?_)
    rintro _ ⟨u, rfl⟩
    dsimp only
    have hu : C.leviEmbedding F (Pi.mulSingle j (u : Langlands.GeneralLinear (C.size j) F)) ∈
        unitaryCompact F N :=
      leviEmbedding_mem_unitaryCompact' (mulSingle_mem_of_mem
        (fun j => unitaryCompact F (C.size j)) j u.2)
    have e : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size j) F)
        (u : Langlands.GeneralLinear (C.size j) F)
        (fun x => slice C z f' 1 (Function.update m j x)) =
        slicePartial (B := C) z 1 j m (Whittaker.rightTranslation ℂ
          (Langlands.GeneralLinear N F) (C.leviEmbedding F (Pi.mulSingle j
            (u : Langlands.GeneralLinear (C.size j) F))) f') := by
      funext x
      change slice C z f' 1 (Function.update m j (x * u)) =
        slice C z (fun y => f' (y * C.leviEmbedding F (Pi.mulSingle j
          (u : Langlands.GeneralLinear (C.size j) F)))) 1 (Function.update m j x)
      rw [update_mul_mulSingle]
      simp only [slice, map_mul, inducingCharacter_mul, inducingCharacter_of_compact C z _
        (mulSingle_mem_of_mem (fun j => unitaryCompact F (C.size j)) j u.2), mul_one]
    rw [e]
    exact hAmem j _ (hWK _ hu f' hfW) m
  exact StageTensor.prodSpan_mono (fun j => inf_le_right) (StageTensor.mem_prodSpan_inf h1 hZ)

open StageTensor in
/-- **Induction in stages for `K`-finite functions.** Let `T_i` be linear maps sending the
`K`-finite functions of the block inductions `I_{D_i}(π_i, s|_i - z_i)` into the block
inductions `I_{D'_i}(ρ_i, s'|_i - z_i)`, commuting there with unitary right translations and
right derivatives. Then `stageMap C z (⊗_i T_i)` sends the `K`-finite functions of
`I_{C.flatten D}(π, s)` to `K`-finite functions of `I_{C.flatten D'}(ρ, s')`. -/
theorem stageMap_flatten_mem_inducedKFinite (z : Fin C.length → ℂ) {D' : BlockRefinement C}
    {ρ : ∀ i, Blocks F (D' i)} {s' : Fin (C.flatten D').length → ℂ}
    {T : ∀ i, (Langlands.GeneralLinear (C.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (C.size i) F → ℂ)}
    (hT : ∀ i, ∀ v ∈ inducedKFinite (π i) (fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i),
      T i v ∈ inducedSpace (ρ i) fun a => s' (C.flattenBlockEquiv D' ⟨i, a⟩) - z i)
    (hTK : ∀ i, ∀ v ∈ inducedKFinite (π i) (fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i),
      ∀ k ∈ unitaryCompact F (C.size i),
        T i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k v) =
          Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (C.size i) F) k (T i v))
    (hTR : ∀ i, ∀ v ∈ inducedKFinite (π i) (fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i),
      ∀ X, T i (rightDerivative (matrixModel F (C.size i)) X v) =
        rightDerivative (matrixModel F (C.size i)) X (T i v))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedKFinite (flattenBlocks D π) s) :
    stageMap C z (tensorMap T) f ∈ inducedKFinite (flattenBlocks D' ρ) s' :=
  stageMap_mem_inducedKFinite (D := D') (V := inducedSpace (flattenBlocks D π) s)
    (Z := fun i => inducedKFinite (π i) fun a => s (C.flattenBlockEquiv D ⟨i, a⟩) - z i)
    (fun _ _ hv => hv.1.1) hT hTK hTR (fun _ hv => hv.1)
    (fun k _ _ hv => rightTranslation_mem_inducedSpace hv k)
    (fun X _ hv => rightDerivative_mem_inducedSpace hv X)
    (fun _ hv u hu g => (hv.2 []).1 u (unipotentSubgroup_le_flatten D hu) g)
    (fun _ hv _ hκ => slice_mem_prodSpan_of_flatten z hv hκ) hf

end FlattenSlices

end Langlands.NormalizedIntertwining.Archimedean.Stages
