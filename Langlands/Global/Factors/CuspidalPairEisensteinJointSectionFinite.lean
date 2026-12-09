import Langlands.Global.Factors.CuspidalPairEisensteinJointBridge
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetAveraging

/-! # Finiteness of cuspidal-pair sections at the infinite places -/

noncomputable section

universe u

open scoped TensorProduct Manifold ContDiff Classical Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Automorphic InfinitePlaceFamily NumberField Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean ArchimedeanGL
open AdelicBlockParabolic Oneplace ArchimedeanSection

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {φ : AdelicGL F (r + t + 2) → ℂ}

/-! ### Expansion under the joint unitary group -/

/-- The right translates of a section by the joint inclusions of unitary families span a
finite-dimensional space. -/
theorem finiteDimensional_jointUnitary_translates (hφ : IsSection T T' φ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun κ : (∀ i : Index F, unitaryCompact (placeField i) (r + t + 2)) =>
        fun x => φ (x * jointInclusion (r + t + 2)
          fun i => (κ i : Langlands.GeneralLinear (r + t + 2) (placeField i))))) := by
  have := hφ.2.2.1
  have hle : Submodule.span ℂ (Set.range
      fun κ : (∀ i : Index F, unitaryCompact (placeField i) (r + t + 2)) =>
        fun x => φ (x * jointInclusion (r + t + 2)
          fun i => (κ i : Langlands.GeneralLinear (r + t + 2) (placeField i)))) ≤
      Submodule.span ℂ (Set.range fun k : PrimitiveAdelicHeight.standardCompact F (r + t + 2) =>
        fun g => φ (g * k.val)) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨κ, rfl⟩
    exact ⟨⟨_, jointInclusion_mem_standardCompact _ fun i => (κ i).property⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

/-- **Expansion under the joint unitary group.** There are finitely many unitary families
`κ a` and functions `c a` on `∏_i GL_N(F_i)`, smooth at each place and with right translates
under the joint unitary group spanning a finite-dimensional space, such that
`φ (x ι(κ')) = ∑_a c a κ' φ (x ι(κ a))` for every unitary family `κ'` and every `x`. -/
theorem exists_jointUnitary_expansion (hφ : IsSection T T' φ) :
    ∃ (d : ℕ) (κ : Fin d → ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i))
      (c : Fin d → (∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)) → ℂ),
      (∀ a i, κ a i ∈ unitaryCompact (placeField i) (r + t + 2)) ∧
      (∀ κ' : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i),
        (∀ i, κ' i ∈ unitaryCompact (placeField i) (r + t + 2)) → ∀ x,
          φ (x * jointInclusion (r + t + 2) κ') =
            ∑ a, c a κ' * φ (x * jointInclusion (r + t + 2) (κ a))) ∧
      (∀ a z i, ContMDiff (matrixModel (placeField i) (r + t + 2)) 𝓘(ℝ, ℂ) ∞
        fun y => c a (Function.update z i y)) ∧
      (∀ a, FiniteDimensional ℂ (Submodule.span ℂ (Set.range
        fun k : (∀ i : Index F, unitaryCompact (placeField i) (r + t + 2)) =>
          fun g : (∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)) =>
            c a fun i => g i * k i))) := by
  classical
  let ι := jointInclusion (F := F) (r + t + 2)
  let gen : (∀ i : Index F, unitaryCompact (placeField i) (r + t + 2)) →
      (AdelicGL F (r + t + 2) → ℂ) := fun κ x =>
    φ (x * ι fun i => (κ i : Langlands.GeneralLinear (r + t + 2) (placeField i)))
  let E := Submodule.span ℂ (Set.range gen)
  have : FiniteDimensional ℂ E := finiteDimensional_jointUnitary_translates hφ
  let gen' : (∀ i : Index F, unitaryCompact (placeField i) (r + t + 2)) → E := fun κ =>
    ⟨gen κ, Submodule.subset_span ⟨κ, rfl⟩⟩
  have hspan' : Submodule.span ℂ (Set.range gen') = ⊤ := by
    apply Submodule.map_injective_of_injective E.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    rfl
  obtain ⟨b, hbs, hbspan, hli⟩ := exists_linearIndependent ℂ (Set.range gen')
  have hfin : b.Finite := hli.setFinite
  let : Fintype b := hfin.fintype
  let basis : Module.Basis b ℂ E := Module.Basis.mk hli (by
    rw [Subtype.range_coe, hbspan, hspan'])
  choose κb hκb using fun x : b => hbs x.2
  choose sb γb hγb using fun x : b =>
    ArchimedeanJacquet.exists_dual_eq_sum_eval E LinearMap.id (fun v _ h => h) (basis.coord x)
  let e := Fintype.equivFin b
  obtain ⟨c, hc⟩ : ∃ c : Fin (Fintype.card b) → (∀ i : Index F, Langlands.GeneralLinear
      (r + t + 2) (placeField i)) → ℂ, ∀ a g,
        c a g = ∑ y ∈ sb (e.symm a), γb (e.symm a) y * φ (y * ι g) := ⟨_, fun _ _ => rfl⟩
  let κ : Fin (Fintype.card b) → ∀ i : Index F, Langlands.GeneralLinear (r + t + 2)
      (placeField i) := fun a i => (κb (e.symm a) i : _)
  -- the expansion of a unitary translate in the basis
  have hexp : ∀ κ' : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i),
      (∀ i, κ' i ∈ unitaryCompact (placeField i) (r + t + 2)) → ∀ x,
        φ (x * ι κ') = ∑ a, c a κ' * φ (x * ι (κ a)) := by
    intro κ' hκ' x
    let v : E := gen' fun i => ⟨κ' i, hκ' i⟩
    have hrepr := basis.sum_repr v
    have hval := congrArg (fun w : E => (w : AdelicGL F (r + t + 2) → ℂ) x) hrepr.symm
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    refine hval.trans ?_
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    · rw [← Module.Basis.coord_apply, hγb, hc]
      rfl
    · rw [Module.Basis.mk_apply, ← hκb]
  refine ⟨Fintype.card b, κ, c, fun a i => (κb (e.symm a) i).property, hexp, ?_, ?_⟩
  · intro a z i
    have hterm : ∀ y ∈ sb (e.symm a), ContMDiff (matrixModel (placeField i) (r + t + 2))
        𝓘(ℝ, ℂ) ∞ fun g => γb (e.symm a) y * φ (y * ι (Function.update z i g)) := by
      intro y _
      have hs := smooth_left_offset hφ (placeModel i) (y * ι (Function.update z i 1))
      have he : (fun g => φ (y * ι (Function.update z i g))) =
          fun g => φ ((y * ι (Function.update z i 1)) * (placeModel i).inclusion (r + t + 2) g) := by
        funext g
        have hu : Function.update z i g = Function.update z i 1 * Pi.mulSingle i g := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp
          · simp [Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj]
        change φ (y * jointInclusion (r + t + 2) (Function.update z i g)) = φ (y *
          jointInclusion (r + t + 2) (Function.update z i 1) * (placeModel i).inclusion _ g)
        rw [hu, map_mul, jointInclusion_mulSingle, mul_assoc]
      have hs' : ContMDiff (matrixModel (placeField i) (r + t + 2)) 𝓘(ℝ, ℂ) ∞
          fun g => φ (y * ι (Function.update z i g)) := by
        rw [he]
        exact hs
      exact (contDiff_const.mul contDiff_id).comp_contMDiff hs'
    simp only [hc]
    exact contMDiff_finsetSum hterm
  · intro a
    obtain ⟨h, hh⟩ : ∃ h : Fin (Fintype.card b) → (∀ i : Index F, Langlands.GeneralLinear
        (r + t + 2) (placeField i)) → ℂ, ∀ a' g,
          h a' g = ∑ y ∈ sb (e.symm a), γb (e.symm a) y * φ (y * ι g * ι (κ a')) :=
      ⟨_, fun _ _ => rfl⟩
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range h)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range h)
    have hle : Submodule.span ℂ (Set.range
        fun k : (∀ i : Index F, unitaryCompact (placeField i) (r + t + 2)) =>
          fun g : (∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)) =>
            c a fun i => g i * k i) ≤ Submodule.span ℂ (Set.range h) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      have hk : (fun g : (∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)) =>
          c a fun i => g i * k i) = ∑ a', c a' (fun i => k i) • h a' := by
        funext g
        have hg : ∀ y, φ (y * ι fun i => g i * (k i : Langlands.GeneralLinear _ (placeField i))) =
            ∑ a', c a' (fun i => k i) * φ (y * ι g * ι (κ a')) := by
          intro y
          rw [show (fun i => g i * (k i : Langlands.GeneralLinear _ (placeField i))) =
            g * fun i => (k i : Langlands.GeneralLinear _ (placeField i)) from rfl, map_mul,
            ← mul_assoc]
          exact hexp _ (fun i => (k i).property) _
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, hh]
        rw [hc]
        simp only [hg, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [SetLike.mem_coe]
      beta_reduce
      rw [hk]
      exact Submodule.sum_mem _ fun a' _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a', rfl⟩)

    exact Submodule.finiteDimensional_of_le hle

/-! ### Finite archimedean support of the represented slices -/

section Support

open private Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice

open Shahidi Semilocal

attribute [local instance] Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace

attribute [local instance] leviCoefficientsAddCommGroup jointFiniteGroup

set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency true

omit [CompactSpace (AdeleQuotient F)] in
/-- The slice functions of a tensor representing the twisted Levi slice at a point of the
standard maximal compact subgroup. -/
theorem finiteSliceEvaluation_of_representsSlice {C₀ : FiniteRealization F (r + 1)}
    {C₁ : FiniteRealization F (t + 1)} {s : ℂ} {k : AdelicGL F (r + t + 2)}
    (hk : k ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2))
    {z : ⨂[ℂ] i, pairCarrier C₀.Space C₁.Space i} (hz : RepresentsSlice C₀ C₁ φ s k z)
    (M : FullLevi F (blockShape r t)) :
    finiteSliceEvaluation C₀ C₁ z M = (levFactor s M)⁻¹ *
      (heightPower F r t s ((blockShape r t).leviEmbedding (Adeles F) M) *
        φ ((blockShape r t).leviEmbedding (Adeles F) M * k)) := by
  have hne : levFactor s M ≠ 0 := mul_ne_zero (Units.ne_zero _) (Complex.exp_ne_zero _)
  rw [eq_inv_mul_iff_mul_eq₀ hne, ← hz M]
  change φ _ * heightPower F r t s _ = _
  rw [heightPower_mul_compact s _ k hk, mul_comm]

/-- The linear map sending a function `f` on `GL_N(𝔸)` to `M ↦ levFactor(M)⁻¹ H^s(M) f(M)`. -/
def compactSliceMap (s : ℂ) :
    (AdelicGL F (r + t + 2) → ℂ) →ₗ[ℂ] (FullLevi F (blockShape r t) → ℂ) :=
  LinearMap.pi fun M => ((levFactor s M)⁻¹ *
    heightPower F r t s ((blockShape r t).leviEmbedding (Adeles F) M)) •
      LinearMap.proj ((blockShape r t).leviEmbedding (Adeles F) M)

omit [CompactSpace (AdeleQuotient F)] in
theorem compactSliceMap_apply (s : ℂ) (f : AdelicGL F (r + t + 2) → ℂ)
    (M : FullLevi F (blockShape r t)) :
    compactSliceMap s f M = (levFactor s M)⁻¹ *
      (heightPower F r t s ((blockShape r t).leviEmbedding (Adeles F) M) *
        f ((blockShape r t).leviEmbedding (Adeles F) M)) := by
  simp only [compactSliceMap, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, mul_assoc]

set_option maxHeartbeats 1000000 in
/-- The tensors representing the twisted Levi slices of a section at the points of the standard
maximal compact subgroup span a finite-dimensional space. -/
theorem finiteDimensional_compactSlices (hφ : IsSection T T' φ)
    (C₀ : FiniteRealization F (r + 1)) (C₁ : FiniteRealization F (t + 1)) (s : ℂ) :
    FiniteDimensional ℂ (Submodule.span ℂ {z : ⨂[ℂ] i, pairCarrier C₀.Space C₁.Space i |
      ∃ k ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2),
        RepresentsSlice C₀ C₁ φ s k z}) := by
  have := hφ.2.2.1
  have hle : (Submodule.span ℂ {z : ⨂[ℂ] i, pairCarrier C₀.Space C₁.Space i |
      ∃ k ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2),
        RepresentsSlice C₀ C₁ φ s k z}).map (finiteSliceEvaluation C₀ C₁) ≤
      (Submodule.span ℂ (Set.range
        fun k : PrimitiveAdelicHeight.standardCompact F (r + t + 2) =>
          fun g => φ (g * k.val))).map (compactSliceMap s) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨z, ⟨k, hk, hz⟩, rfl⟩
    refine ⟨fun g => φ (g * k), Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩, funext fun M => ?_⟩
    exact (compactSliceMap_apply s _ M).trans
      (finiteSliceEvaluation_of_representsSlice hk hz M).symm
  have : FiniteDimensional ℂ ((Submodule.span ℂ {z : ⨂[ℂ] i, pairCarrier C₀.Space C₁.Space i |
      ∃ k ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2),
        RepresentsSlice C₀ C₁ φ s k z}).map (finiteSliceEvaluation C₀ C₁)) :=
    Submodule.finiteDimensional_of_le hle
  exact LinearEquiv.finiteDimensional
    (Submodule.equivMapOfInjective _ (finiteSliceEvaluation_injective C₀ C₁) _).symm

omit [CompactSpace (AdeleQuotient F)] in
/-- The images of a finite-dimensional space of vectors in joint coefficients lie in `W ⊗ ⨂_i V_i`
for finite-dimensional compact-stable subspaces `V_i`. -/
theorem exists_support_of_finiteDimensional {ι : Type*} {𝕜 : ι → Type}
    [∀ i, RCLike (𝕜 i)] {N : ℕ} {B : Langlands.GeneralLinear.BlockShape N}
    {π : ∀ i, Blocks (𝕜 i) B} {W X : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup X]
    [Module ℂ X] (Z : Submodule ℂ X) (P : X →ₗ[ℂ] W ⊗[ℂ] (⨂[ℂ] i, LeviCoefficients (π i)))
    (hZ : FiniteDimensional ℂ Z) :
    ∃ V : ∀ i, Submodule ℂ (LeviCoefficients (π i)), (∀ i, FiniteDimensional ℂ (V i)) ∧
      (∀ i q, ∀ v ∈ V i, compactAction (π i) q v ∈ V i) ∧
      ∀ z ∈ Z, P z ∈ LinearMap.range
        (LinearMap.lTensor W (PiTensorProduct.map fun i => (V i).subtype)) := by
  obtain ⟨S, hS⟩ : (Z.map P).FG := Module.Finite.iff_fg.mp inferInstance
  obtain ⟨V, hV, hVs, hmem⟩ := exists_compactStable_support (π := π) S
  refine ⟨V, hV, hVs, fun z hz => ?_⟩
  have hPZ : P z ∈ Z.map P := Submodule.mem_map_of_mem hz
  rw [← hS] at hPZ
  exact (Submodule.span_le.mpr fun x hx => hmem x hx) hPZ

/-- The range of `id ⊗ g` is stable under `f ⊗ id`, for additive commutative monoids. -/
theorem rTensor_mem_range_lTensor_of_monoid {W X Y : Type*} [AddCommMonoid W] [Module ℂ W]
    [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y] (f : W →ₗ[ℂ] W)
    (g : Y →ₗ[ℂ] X) {x : W ⊗[ℂ] X} (hx : x ∈ LinearMap.range (LinearMap.lTensor W g)) :
    LinearMap.rTensor X f x ∈ LinearMap.range (LinearMap.lTensor W g) := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨LinearMap.rTensor Y f y, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

variable {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)

set_option maxHeartbeats 1000000 in
/-- **Finite archimedean support.** The joint coefficients of the tensors representing the
twisted Levi slices at the points of the standard maximal compact subgroup have archimedean
components in finite-dimensional subspaces stable under the compact Levi subgroups. -/
theorem exists_compactSlice_support (hφ : IsSection T T' φ) (A₀ : T.FiniteSlice)
    (A₁ : (dualRealization T').FiniteSlice) (s : ℂ) :
    ∃ V : ∀ i, Submodule ℂ (LeviCoefficients (π i)), (∀ i, FiniteDimensional ℂ (V i)) ∧
      (∀ i q, ∀ v ∈ V i, compactAction (π i) q v ∈ V i) ∧
      ∀ k ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2),
        ∀ z, RepresentsSlice A₀.subspace A₁.subspace φ s k z →
          pairDecomposition e₀ e₁ (sliceTensorLift A₀ A₁ z) ∈ LinearMap.range
            (LinearMap.lTensor (PairFinite T (dualRealization T'))
              (PiTensorProduct.map fun i => (V i).subtype)) := by
  exact (exists_support_of_finiteDimensional (π := π) _
    ((pairDecomposition e₀ e₁).toLinearMap ∘ₗ sliceTensorLift A₀ A₁)
    (finiteDimensional_compactSlices hφ A₀.subspace A₁.subspace s)).imp fun V h =>
      ⟨h.1, h.2.1, fun k hk z hz => h.2.2 z (Submodule.subset_span ⟨k, hk, hz⟩)⟩

/-- The tensor representing the twisted Levi slice at `x ι_∞(κ)`, for `x` trivial at the infinite
places and `κ` unitary at every infinite place, is a multiple of a finite Levi translate of the
tensor representing the slice at a point of the standard maximal compact subgroup. -/
theorem exists_compact_translate_of_representsSlice (hφ : IsSection T T' φ)
    {C₀ : FiniteRealization F (r + 1)} {C₁ : FiniteRealization F (t + 1)} {s : ℂ}
    (hspan : HasFiniteSliceSpan C₀ C₁ φ)
    {x : AdelicGL F (r + t + 2)} (hx : AdelicGL.infinite F (r + t + 2) x = 1)
    (κ : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i))
    (hκ : ∀ i, κ i ∈ unitaryCompact (placeField i) (r + t + 2))
    {z : ⨂[ℂ] i, pairCarrier C₀.Space C₁.Space i}
    (hz : RepresentsSlice C₀ C₁ φ s (x * jointInclusion (r + t + 2) κ) z) :
    ∃ k ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2), ∃ z₀,
      RepresentsSlice C₀ C₁ φ s k z₀ ∧ ∃ e : FiniteLevi F (blockShape r t),
        z = levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) •
          sliceTranslate C₀ C₁ e z₀ := by
  refine (exists_parabolic_factor' F r t x).elim fun p hp => hp.elim fun k hk => ?_
  refine (exists_parabolic_factor_finite p hk.1 (by rw [hk.2]; exact hx)).elim
    fun q hq => hq.elim fun k' hk' => ?_
  have hk₂ : k' * jointInclusion (r + t + 2) κ ∈
      PrimitiveAdelicHeight.standardCompact F (r + t + 2) :=
    mul_mem hk'.1 (jointInclusion_mem_standardCompact κ hκ)
  refine (exists_representsSlice_compact hspan s ⟨_, hk₂⟩).elim fun z₂ hz₂ => ?_
  have hpt : q.val * (k' * jointInclusion (r + t + 2) κ) = x * jointInclusion (r + t + 2) κ := by
    rw [← mul_assoc, hk'.2.1, hk.2]
  exact ⟨_, hk₂, z₂, hz₂, _,
    hz.unique ((representsSlice_parabolic hφ hz₂ q _ hk'.2.2.2.2.2).congr_point hpt)⟩

set_option maxHeartbeats 1000000 in
/-- The joint coefficients of the finite translates of a multiple of a finite Levi translate of
the tensor representing the slice at a point of the standard maximal compact subgroup lie in the
support of `exists_compactSlice_support`. -/
theorem pairDecomposition_translate_mem_of_compact {A₀ : T.FiniteSlice}
    {A₁ : (dualRealization T').FiniteSlice} {s : ℂ}
    {V : ∀ i, Submodule ℂ (LeviCoefficients (π i))}
    (hV : ∀ k ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2),
        ∀ z, RepresentsSlice A₀.subspace A₁.subspace φ s k z →
          pairDecomposition e₀ e₁ (sliceTensorLift A₀ A₁ z) ∈ LinearMap.range
            (LinearMap.lTensor (PairFinite T (dualRealization T'))
              (PiTensorProduct.map fun i => (V i).subtype)))
    {k : AdelicGL F (r + t + 2)} (hk : k ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2))
    {z₀ z} (hz₀ : RepresentsSlice A₀.subspace A₁.subspace φ s k z₀)
    (e : FiniteLevi F (blockShape r t))
    (hz : z = levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) •
      sliceTranslate A₀.subspace A₁.subspace e z₀)
    (d₀ : FiniteAdelicGL F (r + 1)) (d₁ : FiniteAdelicGL F (t + 1)) :
    pairDecomposition e₀ e₁ (TensorProduct.map (T.realization.finiteRepresentation d₀)
        ((dualRealization T').realization.finiteRepresentation d₁) (sliceTensorLift A₀ A₁ z)) ∈
      LinearMap.range (LinearMap.lTensor (PairFinite T (dualRealization T'))
        (PiTensorProduct.map fun i => (V i).subtype)) := by
  let c := levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e)
  let X := TensorProduct.map (T.realization.finiteRepresentation d₀)
    ((dualRealization T').realization.finiteRepresentation d₁)
  let Y := TensorProduct.map (T.realization.finiteRepresentation (e (0 : Fin 2)))
    ((dualRealization T').realization.finiteRepresentation (e (1 : Fin 2)))
  have key : pairDecomposition e₀ e₁ (X (sliceTensorLift A₀ A₁ z)) =
      c • LinearMap.rTensor _ (TensorProduct.map
        (T.finiteInfiniteDecomposition.finite.toRepresentation d₀)
        ((dualRealization T').finiteInfiniteDecomposition.finite.toRepresentation d₁))
        (LinearMap.rTensor _ (TensorProduct.map
          (T.finiteInfiniteDecomposition.finite.toRepresentation (e (0 : Fin 2)))
          ((dualRealization T').finiteInfiniteDecomposition.finite.toRepresentation (e (1 : Fin 2))))
          (pairDecomposition e₀ e₁ (sliceTensorLift A₀ A₁ z₀))) := calc
    _ = pairDecomposition e₀ e₁ (X (sliceTensorLift A₀ A₁
        (c • sliceTranslate A₀.subspace A₁.subspace e z₀))) :=
      congrArg (fun w => pairDecomposition e₀ e₁ (X (sliceTensorLift A₀ A₁ w))) hz
    _ = pairDecomposition e₀ e₁ (X (c • Y (sliceTensorLift A₀ A₁ z₀))) :=
      congrArg (fun w => pairDecomposition e₀ e₁ (X w))
        ((map_smul _ c _).trans (congrArg (c • ·) (sliceTensorLift_sliceTranslate A₀ A₁ e z₀)))
    _ = c • pairDecomposition e₀ e₁ (X (Y (sliceTensorLift A₀ A₁ z₀))) :=
      (congrArg (pairDecomposition e₀ e₁) (map_smul X c _)).trans (map_smul _ c _)
    _ = _ := congrArg (c • ·) ((pairDecomposition_finite e₀ e₁ d₀ d₁ _).trans
      (congrArg (LinearMap.rTensor _ _) (pairDecomposition_finite e₀ e₁ _ _ _)))
  have h0 := hV k hk z₀ hz₀
  have hmem : c • LinearMap.rTensor _ (TensorProduct.map
        (T.finiteInfiniteDecomposition.finite.toRepresentation d₀)
        ((dualRealization T').finiteInfiniteDecomposition.finite.toRepresentation d₁))
        (LinearMap.rTensor _ (TensorProduct.map
          (T.finiteInfiniteDecomposition.finite.toRepresentation (e (0 : Fin 2)))
          ((dualRealization T').finiteInfiniteDecomposition.finite.toRepresentation (e (1 : Fin 2))))
          (pairDecomposition e₀ e₁ (sliceTensorLift A₀ A₁ z₀))) ∈
        LinearMap.range (LinearMap.lTensor (PairFinite T (dualRealization T'))
          (PiTensorProduct.map fun i => (V i).subtype)) :=
    Submodule.smul_mem _ c (rTensor_mem_range_lTensor_of_monoid _ _
      (rTensor_mem_range_lTensor_of_monoid _ _ h0))
  exact LinearMap.mem_range.mpr
    ((LinearMap.mem_range.mp hmem).imp fun y hy => hy.trans key.symm)

set_option maxHeartbeats 1000000 in
/-- The joint coefficients of the finite translates of the tensor representing the slice at
`x ι_∞(κ)`, for `x` trivial at the infinite places and `κ` unitary at every infinite place, lie in
the support of `exists_compactSlice_support`. -/
theorem pairDecomposition_translate_mem {A₀ : T.FiniteSlice}
    {A₁ : (dualRealization T').FiniteSlice} {s : ℂ}
    {V : ∀ i, Submodule ℂ (LeviCoefficients (π i))}
    (hV : ∀ k ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2),
        ∀ z, RepresentsSlice A₀.subspace A₁.subspace φ s k z →
          pairDecomposition e₀ e₁ (sliceTensorLift A₀ A₁ z) ∈ LinearMap.range
            (LinearMap.lTensor (PairFinite T (dualRealization T'))
              (PiTensorProduct.map fun i => (V i).subtype)))
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan A₀.subspace A₁.subspace φ)
    {x : AdelicGL F (r + t + 2)} (hx : AdelicGL.infinite F (r + t + 2) x = 1)
    (κ : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i))
    (hκ : ∀ i, κ i ∈ unitaryCompact (placeField i) (r + t + 2))
    {z : ⨂[ℂ] i, pairCarrier A₀.subspace.Space A₁.subspace.Space i}
    (hz : RepresentsSlice A₀.subspace A₁.subspace φ s (x * jointInclusion (r + t + 2) κ) z)
    (d₀ : FiniteAdelicGL F (r + 1)) (d₁ : FiniteAdelicGL F (t + 1)) :
    pairDecomposition e₀ e₁ (TensorProduct.map (T.realization.finiteRepresentation d₀)
        ((dualRealization T').realization.finiteRepresentation d₁) (sliceTensorLift A₀ A₁ z)) ∈
      LinearMap.range (LinearMap.lTensor (PairFinite T (dualRealization T'))
        (PiTensorProduct.map fun i => (V i).subtype)) :=
  (exists_compact_translate_of_representsSlice hφ hspan hx κ hκ hz).elim fun _ h =>
    h.2.elim fun _ h' => h'.2.elim fun e he =>
      pairDecomposition_translate_mem_of_compact e₀ e₁ hV h.1 h'.1 e he d₀ d₁

end Support

end Langlands.Global.CuspidalPairEisenstein
